module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Tactic

/-!
# C_3b v2: Certified 19-Point Exact Rational Lower Bound for Kakeya Sum-Difference Constant

Kernel-verified Lean 4 + Mathlib formalization of `C_3b v2`:
There exists an explicit symmetric rational probability law `(X, Y)` supported on the
19-point set `E₁₉ = {(x, y) ∈ [-4, 5]² : x + y ∈ {0, 1}} ⊂ ℤ²` with common denominator
`D = 10^300` such that:
1. Strict positivity, exact normalization `∑ p(x, y) = 1`, exact `(x, y) ↔ (y, x)`
   symmetry (`H(X) = H(Y)`), and strict `(x, y) ↦ x - y` injectivity (`H(X - Y) = H(X, Y)`).
2. Exact 290-decimal-digit rational lower bound:
   `H(X - Y) / max(H(X), H(Y), H(X + Y)) > N_290 / 10^290`
   where `N_290 / 10^290 = 1.7789888414206935498051938874772894751100...08754810635`.

Zero `sorry`, zero custom axioms (`propext`, `Classical.choice`, `Quot.sound` only).
-/

namespace PalomarBase.C_3b_v2

open Finset

set_option exponentiation.threshold 2048
set_option maxRecDepth 4096

/-! ## Part 1: Analytic `atanh` Series Enclosure (Pure Mathlib) -/

/-- Exact derivative of the truncated `atanh` remainder
`f(x) = log((1 + x) / (1 - x)) - 2 * ∑_{k=0}^{K-1} x^(2k+1) / (2k+1)`
on `(-1, 1)` is `2 * x^(2K) / (1 - x^2)`. -/
public lemma hasDerivAt_atanh_rem (K : ℕ) {x : ℝ} (hx1 : -1 < x) (hx2 : x < 1) :
    HasDerivAt
      (fun u : ℝ => Real.log ((1 + u) / (1 - u)) -
        2 * ∑ k ∈ Finset.range K, u ^ (2 * k + 1) / (2 * k + 1 : ℝ))
      (2 * x ^ (2 * K) / (1 - x ^ 2)) x := by
  have h1p : 1 + x ≠ 0 := by linarith
  have h1m : 1 - x ≠ 0 := by linarith
  have h1msq : 1 - x ^ 2 ≠ 0 := by nlinarith
  have hd_log1 : HasDerivAt (fun u : ℝ => Real.log (1 + u)) (1 / (1 + x)) x := by
    have h := (hasDerivAt_id x).const_add (1 : ℝ)
    simpa using h.log h1p
  have hd_log2 : HasDerivAt (fun u : ℝ => Real.log (1 - u)) (-1 / (1 - x)) x := by
    have h := (hasDerivAt_id x).const_sub (1 : ℝ)
    simpa [neg_div] using h.log h1m
  have hd_log : HasDerivAt (fun u : ℝ => Real.log ((1 + u) / (1 - u)))
      (1 / (1 + x) - (-1 / (1 - x))) x := by
    have hsub := hd_log1.sub hd_log2
    refine hsub.congr_of_eventuallyEq ?_
    have hmem : Set.Ioo (-1 : ℝ) 1 ∈ nhds x := Ioo_mem_nhds hx1 hx2
    filter_upwards [hmem] with u hu
    have hu1 : (1 + u) ≠ 0 := by linarith [hu.1]
    have hu2 : (1 - u) ≠ 0 := by linarith [hu.2]
    exact Real.log_div hu1 hu2
  have hd_sum : HasDerivAt
      (fun u : ℝ => ∑ k ∈ Finset.range K, u ^ (2 * k + 1) / (2 * k + 1 : ℝ))
      (∑ k ∈ Finset.range K, x ^ (2 * k)) x := by
    have hterm : ∀ k ∈ Finset.range K,
        HasDerivAt (fun u : ℝ => u ^ (2 * k + 1) / (2 * k + 1 : ℝ)) (x ^ (2 * k)) x := by
      intro k _
      have hpow := hasDerivAt_pow (2 * k + 1) x
      have hdiv := hpow.div_const (2 * k + 1 : ℝ)
      have hne : (2 * k + 1 : ℝ) ≠ 0 := by positivity
      convert hdiv using 1
      push_cast
      field_simp
    simpa using HasDerivAt.fun_sum hterm
  have hgeom : (∑ k ∈ Finset.range K, x ^ (2 * k)) * (1 - x ^ 2) = 1 - x ^ (2 * K) := by
    have hpow : ∀ k, x ^ (2 * k) = (x ^ 2) ^ k := fun k => by rw [pow_mul]
    simp_rw [hpow]
    exact geom_sum_mul_neg (x ^ 2) K
  have hd_all := hd_log.sub (hd_sum.const_mul 2)
  convert hd_all using 1
  field_simp
  nlinarith [hgeom]

/-- **Analytic `atanh` enclosure:** for `0 ≤ t < 1` and any `K : ℕ`,
`2 ∑_{k < K} t^(2k+1)/(2k+1) ≤ log((1+t)/(1-t)) ≤ 2 ∑_{k < K} t^(2k+1)/(2k+1) + 2 t^(2K+1) / ((2K+1)(1 - t^2))`. -/
public theorem atanh_series_bounds {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) (K : ℕ) :
    2 * ∑ k ∈ Finset.range K, t ^ (2 * k + 1) / (2 * k + 1 : ℝ) ≤ Real.log ((1 + t) / (1 - t)) ∧
    Real.log ((1 + t) / (1 - t)) ≤
      2 * ∑ k ∈ Finset.range K, t ^ (2 * k + 1) / (2 * k + 1 : ℝ) +
        2 * t ^ (2 * K + 1) / ((2 * K + 1 : ℝ) * (1 - t ^ 2)) := by
  let f : ℝ → ℝ := fun u =>
    Real.log ((1 + u) / (1 - u)) -
      2 * ∑ k ∈ Finset.range K, u ^ (2 * k + 1) / (2 * k + 1 : ℝ)
  have hf0 : f 0 = 0 := by simp [f]
  have hdf : ∀ u ∈ Set.Icc (0 : ℝ) t, HasDerivAt f (2 * u ^ (2 * K) / (1 - u ^ 2)) u := by
    intro u hu
    exact hasDerivAt_atanh_rem K (by linarith [hu.1]) (by linarith [hu.2])
  have hf_cont : ContinuousOn f (Set.Icc 0 t) :=
    fun u hu => (hdf u hu).continuousAt.continuousWithinAt
  have hf_mono : MonotoneOn f (Set.Icc 0 t) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 t) hf_cont
    · intro u hu
      rw [interior_Icc] at hu
      exact (hdf u (Set.Ioo_subset_Icc_self hu)).differentiableAt.differentiableWithinAt
    · intro u hu
      rw [interior_Icc] at hu
      rw [(hdf u (Set.Ioo_subset_Icc_self hu)).deriv]
      have hu0 : 0 ≤ u := hu.1.le
      have hu1 : u < 1 := by linarith [hu.2]
      have hden : 0 < 1 - u ^ 2 := by nlinarith
      positivity
  have hlow : 0 ≤ f t := by
    rw [← hf0]
    exact hf_mono (Set.left_mem_Icc.mpr ht0) (Set.right_mem_Icc.mpr ht0) ht0
  let g : ℝ → ℝ := fun u =>
    2 * u ^ (2 * K + 1) / ((2 * K + 1 : ℝ) * (1 - t ^ 2)) - f u
  have hg0 : g 0 = 0 := by simp [g, hf0]
  have hdg : ∀ u ∈ Set.Icc (0 : ℝ) t,
      HasDerivAt g (2 * u ^ (2 * K) / (1 - t ^ 2) - 2 * u ^ (2 * K) / (1 - u ^ 2)) u := by
    intro u hu
    have hpow := (hasDerivAt_pow (2 * K + 1) u).const_mul 2
    have hdiv := hpow.div_const ((2 * K + 1 : ℝ) * (1 - t ^ 2))
    have hsub := hdiv.sub (hdf u hu)
    convert hsub using 1
    have hne1 : (2 * K + 1 : ℝ) ≠ 0 := by positivity
    have hne2 : 1 - t ^ 2 ≠ 0 := by nlinarith
    push_cast
    field_simp
  have hg_cont : ContinuousOn g (Set.Icc 0 t) :=
    fun u hu => (hdg u hu).continuousAt.continuousWithinAt
  have hg_mono : MonotoneOn g (Set.Icc 0 t) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 t) hg_cont
    · intro u hu
      rw [interior_Icc] at hu
      exact (hdg u (Set.Ioo_subset_Icc_self hu)).differentiableAt.differentiableWithinAt
    · intro u hu
      rw [interior_Icc] at hu
      rw [(hdg u (Set.Ioo_subset_Icc_self hu)).deriv]
      have hu0 : 0 ≤ u := hu.1.le
      have hut : u ≤ t := hu.2.le
      have hden_t : 0 < 1 - t ^ 2 := by nlinarith
      have hden_u : 0 < 1 - u ^ 2 := by nlinarith
      have hden_le : 1 - t ^ 2 ≤ 1 - u ^ 2 := by nlinarith
      have hdiv_le : 2 * u ^ (2 * K) / (1 - u ^ 2) ≤ 2 * u ^ (2 * K) / (1 - t ^ 2) :=
        div_le_div_of_nonneg_left (by positivity) hden_t hden_le
      linarith
  have hhi : 0 ≤ g t := by
    rw [← hg0]
    exact hg_mono (Set.left_mem_Icc.mpr ht0) (Set.right_mem_Icc.mpr ht0) ht0
  constructor
  · dsimp only [f] at hlow; linarith
  · dsimp only [g, f] at hhi; linarith

/-! ## Part 2: Executable Fixed-Point Dyadic `atanh` & `log` Soundness -/

@[expose] public def SCALE_BITS : ℕ := 1080
@[expose] public def ONE : ℕ := 2 ^ SCALE_BITS

/-- Executable loop computing `(s_lo, s_hi, u_lo, u_hi)` for `K` terms of
`2 * ONE * ∑_{k < K} (p/q)^(2k+1) / (2k+1)`. -/
@[expose] public def atanhLoop (p q : ℕ) : ℕ → ℕ × ℕ × ℕ × ℕ
  | 0 =>
    let num := 2 * ONE * p
    (0, 0, num / q, (num + q - 1) / q)
  | k + 1 =>
    let (s_lo, s_hi, u_lo, u_hi) := atanhLoop p q k
    let d := 2 * k + 1
    let s_lo' := s_lo + u_lo / d
    let s_hi' := s_hi + (u_hi + d - 1) / d
    let p2 := p * p
    let q2 := q * q
    let u_lo' := (u_lo * p2) / q2
    let u_hi' := (u_hi * p2 + q2 - 1) / q2
    (s_lo', s_hi', u_lo', u_hi')

/-- Certified integer bounds `(lo, hi)` for `ONE * log((q + p) / (q - p))`
with `0 ≤ p < q`, using `K` series terms plus geometric tail. -/
@[expose] public def atanhIntBounds (p q K : ℕ) : ℕ × ℕ :=
  if p == 0 then (0, 0)
  else
    let (s_lo, s_hi, _u_lo, u_hi) := atanhLoop p q K
    let tail_den := (2 * K + 1) * (q * q - p * p)
    let tail_hi := (u_hi * (q * q) + tail_den - 1) / tail_den
    (s_lo, s_hi + tail_hi)

public lemma nat_div_le_real_div (a b : ℕ) : ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  by_cases hb : b = 0
  · subst hb; simp
  · have hb' : (0 : ℝ) < (b : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hb
    rw [le_div_iff₀ hb']
    exact_mod_cast Nat.div_mul_le_self a b

public lemma real_div_le_nat_ceil_div (a : ℕ) {b : ℕ} (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ (((a + b - 1) / b : ℕ) : ℝ) := by
  have hb' : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  rw [div_le_iff₀ hb']
  have h1 : a ≤ ((a + b - 1) / b) * b := by
    have hmod : ((a + b - 1) / b) * b + (a + b - 1) % b = a + b - 1 := by
      rw [mul_comm]; exact Nat.div_add_mod (a + b - 1) b
    have hlt := Nat.mod_lt (a + b - 1) hb
    omega
  exact_mod_cast h1

public lemma atanhLoop_sound {p q : ℕ} (hq : 0 < q) (K : ℕ) :
    let res := atanhLoop p q K
    let t : ℝ := (p : ℝ) / (q : ℝ)
    ((res.1 : ℝ) ≤ 2 * (ONE : ℝ) * ∑ k ∈ Finset.range K, t ^ (2 * k + 1) / (2 * k + 1 : ℝ)) ∧
    (2 * (ONE : ℝ) * ∑ k ∈ Finset.range K, t ^ (2 * k + 1) / (2 * k + 1 : ℝ) ≤ (res.2.1 : ℝ)) ∧
    ((res.2.2.1 : ℝ) ≤ 2 * (ONE : ℝ) * t ^ (2 * K + 1)) ∧
    (2 * (ONE : ℝ) * t ^ (2 * K + 1) ≤ (res.2.2.2 : ℝ)) := by
  induction K with
  | zero =>
    simp only [atanhLoop, Finset.range_zero, Finset.sum_empty, mul_zero, Nat.cast_zero,
      le_refl, true_and, mul_zero, zero_add, pow_one]
    constructor
    · calc (((2 * ONE * p) / q : ℕ) : ℝ)
          ≤ ((2 * ONE * p : ℕ) : ℝ) / (q : ℝ) := nat_div_le_real_div _ _
        _ = 2 * (ONE : ℝ) * ((p : ℝ) / (q : ℝ)) := by push_cast; ring
    · calc 2 * (ONE : ℝ) * ((p : ℝ) / (q : ℝ))
          = ((2 * ONE * p : ℕ) : ℝ) / (q : ℝ) := by push_cast; ring
        _ ≤ (((2 * ONE * p + q - 1) / q : ℕ) : ℝ) := real_div_le_nat_ceil_div _ hq
  | succ k ih =>
    rcases ih with ⟨hs_lo, hs_hi, hu_lo, hu_hi⟩
    set r := atanhLoop p q k
    set t : ℝ := (p : ℝ) / (q : ℝ)
    have hq2 : 0 < q * q := Nat.mul_pos hq hq
    have hd : 0 < 2 * k + 1 := by omega
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
    have hq2_pos : (0 : ℝ) < (q * q : ℕ) := by exact_mod_cast hq2
    have hd_pos : (0 : ℝ) < (2 * k + 1 : ℕ) := by exact_mod_cast hd
    have hpow_step : t ^ (2 * (k + 1) + 1) = t ^ (2 * k + 1) * (((p * p : ℕ) : ℝ) / ((q * q : ℕ) : ℝ)) := by
      dsimp only [t]; push_cast; ring
    simp only [atanhLoop, Finset.sum_range_succ, mul_add]
    refine ⟨?_, ?_, ?_, ?_⟩
    · push_cast
      have hterm : ((r.2.2.1 / (2 * k + 1) : ℕ) : ℝ) ≤
          2 * (ONE : ℝ) * (t ^ (2 * k + 1) / (2 * k + 1 : ℝ)) := by
        calc ((r.2.2.1 / (2 * k + 1) : ℕ) : ℝ)
            ≤ (r.2.2.1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ) := nat_div_le_real_div _ _
          _ ≤ (2 * (ONE : ℝ) * t ^ (2 * k + 1)) / ((2 * k + 1 : ℕ) : ℝ) :=
              div_le_div_of_nonneg_right hu_lo hd_pos.le
          _ = 2 * (ONE : ℝ) * (t ^ (2 * k + 1) / (2 * k + 1 : ℝ)) := by push_cast; ring
      linarith
    · push_cast
      have hterm : 2 * (ONE : ℝ) * (t ^ (2 * k + 1) / (2 * k + 1 : ℝ)) ≤
          (((r.2.2.2 + (2 * k + 1) - 1) / (2 * k + 1) : ℕ) : ℝ) := by
        calc 2 * (ONE : ℝ) * (t ^ (2 * k + 1) / (2 * k + 1 : ℝ))
            = (2 * (ONE : ℝ) * t ^ (2 * k + 1)) / ((2 * k + 1 : ℕ) : ℝ) := by push_cast; ring
          _ ≤ (r.2.2.2 : ℝ) / ((2 * k + 1 : ℕ) : ℝ) :=
              div_le_div_of_nonneg_right hu_hi hd_pos.le
          _ ≤ (((r.2.2.2 + (2 * k + 1) - 1) / (2 * k + 1) : ℕ) : ℝ) :=
              real_div_le_nat_ceil_div _ hd
      linarith
    · calc (((r.2.2.1 * (p * p)) / (q * q) : ℕ) : ℝ)
          ≤ ((r.2.2.1 * (p * p) : ℕ) : ℝ) / ((q * q : ℕ) : ℝ) := nat_div_le_real_div _ _
        _ = (r.2.2.1 : ℝ) * (((p * p : ℕ) : ℝ) / ((q * q : ℕ) : ℝ)) := by push_cast; ring
        _ ≤ (2 * (ONE : ℝ) * t ^ (2 * k + 1)) * (((p * p : ℕ) : ℝ) / ((q * q : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_right hu_lo (by positivity)
        _ = 2 * (ONE : ℝ) * t ^ (2 * (k + 1) + 1) := by rw [hpow_step]; ring
    · calc 2 * (ONE : ℝ) * t ^ (2 * (k + 1) + 1)
          = (2 * (ONE : ℝ) * t ^ (2 * k + 1)) * (((p * p : ℕ) : ℝ) / ((q * q : ℕ) : ℝ)) := by
            rw [hpow_step]; ring
        _ ≤ (r.2.2.2 : ℝ) * (((p * p : ℕ) : ℝ) / ((q * q : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_right hu_hi (by positivity)
        _ = ((r.2.2.2 * (p * p) : ℕ) : ℝ) / ((q * q : ℕ) : ℝ) := by push_cast; ring
        _ ≤ (((r.2.2.2 * (p * p) + q * q - 1) / (q * q) : ℕ) : ℝ) :=
            real_div_le_nat_ceil_div _ hq2

public lemma atanhIntBounds_sound {p q : ℕ} (hpq : p < q) (K : ℕ) :
    let (lo, hi) := atanhIntBounds p q K
    (lo : ℝ) ≤ (ONE : ℝ) * Real.log (((q : ℝ) + (p : ℝ)) / ((q : ℝ) - (p : ℝ))) ∧
    (ONE : ℝ) * Real.log (((q : ℝ) + (p : ℝ)) / ((q : ℝ) - (p : ℝ))) ≤ (hi : ℝ) := by
  have hq : 0 < q := by omega
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  by_cases hp0 : p = 0
  · subst hp0
    simp only [atanhIntBounds, beq_self_eq_true, ↓reduceIte, Nat.cast_zero, add_zero, sub_zero,
      div_self hq_pos.ne', Real.log_one, mul_zero, le_refl, and_self]
  · have hp_beq : (p == 0) = false := beq_false_of_ne hp0
    simp only [atanhIntBounds, hp_beq, Bool.false_eq_true, ↓reduceIte]
    have ht0 : (0 : ℝ) ≤ (p : ℝ) / (q : ℝ) := by positivity
    have ht1 : (p : ℝ) / (q : ℝ) < 1 := (div_lt_one hq_pos).mpr (by exact_mod_cast hpq)
    have hlog_eq : ((q : ℝ) + (p : ℝ)) / ((q : ℝ) - (p : ℝ)) =
        (1 + (p : ℝ) / (q : ℝ)) / (1 - (p : ℝ) / (q : ℝ)) := by
      field_simp
    rw [hlog_eq]
    have hseries := atanh_series_bounds ht0 ht1 K
    have hloop := atanhLoop_sound (p := p) hq K
    rcases hloop with ⟨hs_lo, hs_hi, _hu_lo, hu_hi⟩
    have hONE : (0 : ℝ) ≤ (ONE : ℝ) := by positivity
    have hlow := mul_le_mul_of_nonneg_left hseries.1 hONE
    have hhigh := mul_le_mul_of_nonneg_left hseries.2 hONE
    constructor
    · linarith
    · set r := atanhLoop p q K
      have hq2_gt_p2 : p * p < q * q := Nat.mul_lt_mul'' hpq hpq
      have htd_pos : 0 < (2 * K + 1) * (q * q - p * p) :=
        Nat.mul_pos (by omega) (Nat.sub_pos_of_lt hq2_gt_p2)
      have htd_real : (((2 * K + 1) * (q * q - p * p) : ℕ) : ℝ) =
          (2 * K + 1 : ℝ) * ((q : ℝ) ^ 2 - (p : ℝ) ^ 2) := by
        rw [Nat.cast_mul, Nat.cast_sub hq2_gt_p2.le]
        push_cast
        ring
      have htail_le : (ONE : ℝ) * (2 * ((p : ℝ) / (q : ℝ)) ^ (2 * K + 1) /
          ((2 * K + 1 : ℝ) * (1 - ((p : ℝ) / (q : ℝ)) ^ 2))) ≤
          (((r.2.2.2 * (q * q) + (2 * K + 1) * (q * q - p * p) - 1) /
            ((2 * K + 1) * (q * q - p * p)) : ℕ) : ℝ) := by
        have hden_pos : (0 : ℝ) < (2 * K + 1 : ℝ) * ((q : ℝ) ^ 2 - (p : ℝ) ^ 2) := by
          have hpq_r : (p : ℝ) < (q : ℝ) := by exact_mod_cast hpq
          have : (p : ℝ) ^ 2 < (q : ℝ) ^ 2 := by nlinarith
          nlinarith
        have hrew : (ONE : ℝ) * (2 * ((p : ℝ) / (q : ℝ)) ^ (2 * K + 1) /
            ((2 * K + 1 : ℝ) * (1 - ((p : ℝ) / (q : ℝ)) ^ 2))) =
            (2 * (ONE : ℝ) * ((p : ℝ) / (q : ℝ)) ^ (2 * K + 1) * (q : ℝ) ^ 2) /
              ((2 * K + 1 : ℝ) * ((q : ℝ) ^ 2 - (p : ℝ) ^ 2)) := by
          field_simp
        rw [hrew]
        calc (2 * (ONE : ℝ) * ((p : ℝ) / (q : ℝ)) ^ (2 * K + 1) * (q : ℝ) ^ 2) /
              ((2 * K + 1 : ℝ) * ((q : ℝ) ^ 2 - (p : ℝ) ^ 2))
            ≤ ((r.2.2.2 : ℝ) * (q : ℝ) ^ 2) /
              ((2 * K + 1 : ℝ) * ((q : ℝ) ^ 2 - (p : ℝ) ^ 2)) := by
              apply div_le_div_of_nonneg_right _ hden_pos.le
              exact mul_le_mul_of_nonneg_right hu_hi (by positivity)
          _ = ((r.2.2.2 * (q * q) : ℕ) : ℝ) / (((2 * K + 1) * (q * q - p * p) : ℕ) : ℝ) := by
              rw [htd_real]; push_cast; ring
          _ ≤ (((r.2.2.2 * (q * q) + (2 * K + 1) * (q * q - p * p) - 1) /
                ((2 * K + 1) * (q * q - p * p)) : ℕ) : ℝ) :=
              real_div_le_nat_ceil_div _ htd_pos
      push_cast
      linarith

/-- Certified integer bounds `(lo, hi)` for `ONE * log 2 = ONE * log((3+1)/(3-1))`. -/
@[expose] public def LN2_BOUNDS : ℕ × ℕ := atanhIntBounds 1 3 350

public lemma ln2_bounds_sound :
    (LN2_BOUNDS.1 : ℝ) ≤ (ONE : ℝ) * Real.log 2 ∧
    (ONE : ℝ) * Real.log 2 ≤ (LN2_BOUNDS.2 : ℝ) := by
  have h := atanhIntBounds_sound (p := 1) (q := 3) (by omega) 350
  have h2 : (((3 : ℕ) : ℝ) + ((1 : ℕ) : ℝ)) / (((3 : ℕ) : ℝ) - ((1 : ℕ) : ℝ)) = 2 := by norm_num
  rw [h2] at h
  exact h

/-- Certified integer bounds `(lo, hi)` in `ℤ` for `ONE * (-log(c / D)) = ONE * log(D / c)`. -/
@[expose] public def lnNegProbBounds (c D : ℕ) : ℤ × ℤ :=
  if c == D then (0, 0)
  else
    let e0 := Nat.log2 D - Nat.log2 c
    let e1 := if 3 * D > 4 * (c * 2 ^ e0) then e0 + 1 else e0
    let e := if e1 > 0 ∧ 3 * D < 2 * (c * 2 ^ e1) then e1 - 1 else e1
    let a := D
    let b := c * 2 ^ e
    let (ln2_lo, ln2_hi) := LN2_BOUNDS
    if a ≥ b then
      let (r_lo, r_hi) := atanhIntBounds (a - b) (a + b) 240
      ((e * ln2_lo + r_lo : ℕ), (e * ln2_hi + r_hi : ℕ))
    else
      let (r_lo, r_hi) := atanhIntBounds (b - a) (a + b) 240
      ((e * ln2_lo : ℤ) - (r_hi : ℤ), (e * ln2_hi : ℤ) - (r_lo : ℤ))

public lemma lnNegProbBounds_sound {c D : ℕ} (hc : 0 < c) (hD : 0 < D) :
    let (lo, hi) := lnNegProbBounds c D
    (lo : ℝ) ≤ (ONE : ℝ) * (-Real.log ((c : ℝ) / (D : ℝ))) ∧
    (ONE : ℝ) * (-Real.log ((c : ℝ) / (D : ℝ))) ≤ (hi : ℝ) := by
  have hc' : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
  have hD' : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hneg : -Real.log ((c : ℝ) / (D : ℝ)) = Real.log ((D : ℝ) / (c : ℝ)) := by
    rw [Real.log_div hc'.ne' hD'.ne', Real.log_div hD'.ne' hc'.ne']; ring
  rw [hneg]
  by_cases hcd : c = D
  · subst hcd
    simp only [lnNegProbBounds, beq_self_eq_true, ↓reduceIte, div_self hc'.ne', Real.log_one,
      mul_zero, Int.cast_zero, le_refl, and_self]
  · have hbeq : (c == D) = false := beq_false_of_ne hcd
    simp only [lnNegProbBounds, hbeq, Bool.false_eq_true, ↓reduceIte]
    set e0 := Nat.log2 D - Nat.log2 c
    set e1 := if 3 * D > 4 * (c * 2 ^ e0) then e0 + 1 else e0
    set e := if e1 > 0 ∧ 3 * D < 2 * (c * 2 ^ e1) then e1 - 1 else e1
    set b := c * 2 ^ e
    have hb : 0 < b := Nat.mul_pos hc (Nat.pos_of_ne_zero (by positivity))
    have hb' : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
    have h2e : (0 : ℝ) < (2 : ℝ) ^ e := by positivity
    have hsplit : Real.log ((D : ℝ) / (c : ℝ)) =
        (e : ℝ) * Real.log 2 + Real.log ((D : ℝ) / (b : ℝ)) := by
      have hrew : (D : ℝ) / (c : ℝ) = (2 : ℝ) ^ e * ((D : ℝ) / (b : ℝ)) := by
        dsimp only [b]; push_cast; field_simp
      rw [hrew, Real.log_mul h2e.ne' (div_pos hD' hb').ne', Real.log_pow]
    have hln2 := ln2_bounds_sound
    have he_nonneg : (0 : ℝ) ≤ (e : ℝ) := by positivity
    have he_lo : (e : ℝ) * (LN2_BOUNDS.1 : ℝ) ≤ (ONE : ℝ) * ((e : ℝ) * Real.log 2) := by
      have h := mul_le_mul_of_nonneg_left hln2.1 he_nonneg
      linarith
    have he_hi : (ONE : ℝ) * ((e : ℝ) * Real.log 2) ≤ (e : ℝ) * (LN2_BOUNDS.2 : ℝ) := by
      have h := mul_le_mul_of_nonneg_left hln2.2 he_nonneg
      linarith
    split_ifs with hab
    · have hlt : D - b < D + b := by omega
      have hat := atanhIntBounds_sound hlt 240
      dsimp only at hat
      have hfrac : (((D + b : ℕ) : ℝ) + ((D - b : ℕ) : ℝ)) /
          (((D + b : ℕ) : ℝ) - ((D - b : ℕ) : ℝ)) = (D : ℝ) / (b : ℝ) := by
        rw [Nat.cast_add, Nat.cast_sub hab]
        have h1 : (D : ℝ) + (b : ℝ) + ((D : ℝ) - (b : ℝ)) = 2 * (D : ℝ) := by ring
        have h2 : (D : ℝ) + (b : ℝ) - ((D : ℝ) - (b : ℝ)) = 2 * (b : ℝ) := by ring
        rw [h1, h2]; field_simp
      rw [hfrac] at hat
      rw [hsplit, mul_add]
      push_cast
      constructor <;> linarith [hat.1, hat.2, he_lo, he_hi]
    · have hba : D ≤ b := by omega
      have hlt : b - D < D + b := by omega
      have hat := atanhIntBounds_sound hlt 240
      dsimp only at hat
      have hfrac : (((D + b : ℕ) : ℝ) + ((b - D : ℕ) : ℝ)) /
          (((D + b : ℕ) : ℝ) - ((b - D : ℕ) : ℝ)) = (b : ℝ) / (D : ℝ) := by
        rw [Nat.cast_add, Nat.cast_sub hba]
        have h1 : (D : ℝ) + (b : ℝ) + ((b : ℝ) - (D : ℝ)) = 2 * (b : ℝ) := by ring
        have h2 : (D : ℝ) + (b : ℝ) - ((b : ℝ) - (D : ℝ)) = 2 * (D : ℝ) := by ring
        rw [h1, h2]; field_simp
      rw [hfrac] at hat
      have hlog_inv : Real.log ((D : ℝ) / (b : ℝ)) = -Real.log ((b : ℝ) / (D : ℝ)) := by
        rw [Real.log_div hD'.ne' hb'.ne', Real.log_div hb'.ne' hD'.ne']; ring
      rw [hsplit, hlog_inv, mul_add, mul_neg]
      push_cast
      constructor <;> linarith [hat.1, hat.2, he_lo, he_hi]

/-! ## Part 3: Exact 19-Point Witness & Certified Entropy Lower Bound -/

@[expose] public def D19 : ℕ := 10 ^ 300

@[expose] public def CLAIMED_NUM : ℕ :=
  177898884142069354980519388747728947511000857746831035126181630976374130109562518065864398249347024477687527077133341178177257127530763662650981528066108365850898437834649525394579606985419799269632593057205673684711620361877184096106185126453576889716973656023467988886397498612408754810635

@[expose] public def CLAIMED_DEN : ℕ := 10 ^ 290

@[expose] public def support19 (i : Fin 19) : ℤ × ℤ :=
  match i.val with
  | 0  => (-4, 4)
  | 1  => (-4, 5)
  | 2  => (-3, 3)
  | 3  => (-3, 4)
  | 4  => (-2, 2)
  | 5  => (-2, 3)
  | 6  => (-1, 1)
  | 7  => (-1, 2)
  | 8  => (0, 0)
  | 9  => (0, 1)
  | 10 => (1, -1)
  | 11 => (1, 0)
  | 12 => (2, -2)
  | 13 => (2, -1)
  | 14 => (3, -3)
  | 15 => (3, -2)
  | 16 => (4, -4)
  | 17 => (4, -3)
  | _  => (5, -4)

@[expose] public def num19 (i : Fin 19) : ℕ :=
  match i.val with
  | 0  => 19967951885349226927824537289099915269755317321896409446206462737039361369770350434702686836995694601546712316682464578924273510224247990514436273086623395330852364
  | 1  => 10012939562923484922487
  | 2  => 1405519909948691986479137442834436057168627733972215502621618552354803469204576451121033506270014382068368652659655900722094677296503577001379653181239938650739489256885672051573886435371584350427121977282268922544661725900438640875639978151255733673977297602262116535
  | 3  => 68977486414797734764025334002993348201787700076742830551291647054680485627949073239162994013940230815992385570953172196703141093882689828845191471768089359222122107947336639815730058699719374328399362057259729746332741607827121140676
  | 4  => 21948880049702064522424736655636210355872276410545181127841390547656357147578805634625492285111170652029750810781860325933284383173829257696283940946188166177783506074861283736187022821792149095282711311562826542718531740593633101418412853769520901688630212311353431249705453647282844228712823
  | 5  => 97361833892100293951045753456473831669434160745636917713227506178206287982115447437459554084207471168460795664600396414219337333510976432617774539088890534214965043418570848078797354776877661751958363852838897788853304071099617039783370246288229274300457210423126675932045628509279549
  | 6  => 28152951098208187450922173968724534758570993275854963733270936958930498270317662824828230429201153187997873006007266776391312202036310218610702312651904945335383839353257190383752549253370213783644079312390045182749720963282258540062445502299067033390419536917903734975379638479864454416809320869638
  | 7  => 249659158235346170979535395401209777013942503202541728001115080877339323337483119540066289524007446732873327085066573156876389744814864030639205792251378565745310794384987255601926448007578693423740914789001568909382545487336025734875114979892771814260142398996432827316740248559996281199697362762
  | 8  => 494714066770996394581526995777558290159803228269355789665793374609701047202732237797973751331385058374177109224176711051562572579035761375743914364624749825069600498685562720348138980224298347529200524628500522706897405376824923291825120995708095263302006069871781757823488805734229037843608902375196
  | 9  => 224240334409178122023436378222063098182639689048170040589046552740907231806966639421284563922087239455784970541069468017956972923583447962071549477493983183085591310342627137380797145396838806379225732757939493245147902599129028115733725911386507607362970571644937115191516045646038705959965593555568
  | 10 => 28152951098208187450922173968724534758570993275854963733270936958930498270317662824828230429201153187997873006007266776391312202036310218610702312651904945335383839353257190383752549253370213783644079312390045182749720963282258540062445502299067033390419536917903734975379638479864454416809320869638
  | 11 => 224240334409178122023436378222063098182639689048170040589046552740907231806966639421284563922087239455784970541069468017956972923583447962071549477493983183085591310342627137380797145396838806379225732757939493245147902599129028115733725911386507607362970571644937115191516045646038705959965593555568
  | 12 => 21948880049702064522424736655636210355872276410545181127841390547656357147578805634625492285111170652029750810781860325933284383173829257696283940946188166177783506074861283736187022821792149095282711311562826542718531740593633101418412853769520901688630212311353431249705453647282844228712823
  | 13 => 249659158235346170979535395401209777013942503202541728001115080877339323337483119540066289524007446732873327085066573156876389744814864030639205792251378565745310794384987255601926448007578693423740914789001568909382545487336025734875114979892771814260142398996432827316740248559996281199697362762
  | 14 => 1405519909948691986479137442834436057168627733972215502621618552354803469204576451121033506270014382068368652659655900722094677296503577001379653181239938650739489256885672051573886435371584350427121977282268922544661725900438640875639978151255733673977297602262116535
  | 15 => 97361833892100293951045753456473831669434160745636917713227506178206287982115447437459554084207471168460795664600396414219337333510976432617774539088890534214965043418570848078797354776877661751958363852838897788853304071099617039783370246288229274300457210423126675932045628509279549
  | 16 => 19967951885349226927824537289099915269755317321896409446206462737039361369770350434702686836995694601546712316682464578924273510224247990514436273086623395330852364
  | 17 => 68977486414797734764025334002993348201787700076742830551291647054680485627949073239162994013940230815992385570953172196703141093882689828845191471768089359222122107947336639815730058699719374328399362057259729746332741607827121140676
  | _  => 10012939562923484922487

/-- Discrete Shannon entropy (in nats) of a probability vector on a finite set. -/
@[expose] public noncomputable def shannonEntropy {α : Type*} [DecidableEq α] (s : Finset α) (p : α → ℝ) : ℝ :=
  ∑ a ∈ s, -(p a * Real.log (p a))

@[expose] public noncomputable def prob19 (i : Fin 19) : ℝ := (num19 i : ℝ) / (D19 : ℝ)

@[expose] public def margCount (f : ℤ × ℤ → ℤ) (z : ℤ) : ℕ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin 19 => f (support19 i) = z), num19 i

@[expose] public noncomputable def margProb (f : ℤ × ℤ → ℤ) (z : ℤ) : ℝ :=
  (margCount f z : ℝ) / (D19 : ℝ)

@[expose] public def valsX : Finset ℤ := Finset.image (fun i : Fin 19 => (support19 i).1) Finset.univ
@[expose] public def valsY : Finset ℤ := Finset.image (fun i : Fin 19 => (support19 i).2) Finset.univ
@[expose] public def valsS : Finset ℤ := Finset.image (fun i : Fin 19 => (support19 i).1 + (support19 i).2) Finset.univ
@[expose] public def valsD : Finset ℤ := Finset.image (fun i : Fin 19 => (support19 i).1 - (support19 i).2) Finset.univ

@[expose] public noncomputable def H_X : ℝ := shannonEntropy valsX (margProb Prod.fst)
@[expose] public noncomputable def H_Y : ℝ := shannonEntropy valsY (margProb Prod.snd)
@[expose] public noncomputable def H_S : ℝ := shannonEntropy valsS (margProb (fun p => p.1 + p.2))
@[expose] public noncomputable def H_D : ℝ := shannonEntropy valsD (margProb (fun p => p.1 - p.2))

public theorem support19_injective : Function.Injective support19 := by decide
public theorem diff19_injective : Function.Injective (fun i : Fin 19 => (support19 i).1 - (support19 i).2) := by decide
public theorem num19_pos : ∀ i : Fin 19, 0 < num19 i := by decide
public theorem num19_sum : ∑ i : Fin 19, num19 i = D19 := by decide

public theorem prob19_normalized : ∑ i : Fin 19, prob19 i = 1 := by
  unfold prob19
  rw [← Finset.sum_div]
  have hsum : (∑ i : Fin 19, (num19 i : ℝ)) = (D19 : ℝ) := by
    exact_mod_cast num19_sum
  rw [hsum]
  have hD : (D19 : ℝ) ≠ 0 := by unfold D19; positivity
  exact div_self hD

/-- Exact `(x, y) ↔ (y, x)` symmetry implies `H(X) = H(Y)`. -/
public theorem H_X_eq_H_Y : H_X = H_Y := by
  have hvals : valsX = valsY := by decide
  have hcnt : ∀ z ∈ valsX, margCount Prod.fst z = margCount Prod.snd z := by decide
  unfold H_X H_Y shannonEntropy margProb
  rw [← hvals]
  apply Finset.sum_congr rfl
  intro z hz
  rw [hcnt z hz]

/-- Exact integer entropy enclosure `(H_lo, H_hi)` for `(D19 * ONE) * shannonEntropy s (margProb f)`. -/
@[expose] public def margEntropyBounds (s : Finset ℤ) (f : ℤ × ℤ → ℤ) : ℤ × ℤ :=
  (∑ z ∈ s, (margCount f z : ℤ) * (lnNegProbBounds (margCount f z) D19).1,
   ∑ z ∈ s, (margCount f z : ℤ) * (lnNegProbBounds (margCount f z) D19).2)

public lemma margEntropyBounds_sound (s : Finset ℤ) (f : ℤ × ℤ → ℤ)
    (hpos : ∀ z ∈ s, 0 < margCount f z) :
    ((margEntropyBounds s f).1 : ℝ) ≤ (D19 : ℝ) * (ONE : ℝ) * shannonEntropy s (margProb f) ∧
    (D19 : ℝ) * (ONE : ℝ) * shannonEntropy s (margProb f) ≤ ((margEntropyBounds s f).2 : ℝ) := by
  have hD : 0 < D19 := by unfold D19; positivity
  have hD' : (0 : ℝ) < (D19 : ℝ) := by exact_mod_cast hD
  unfold margEntropyBounds shannonEntropy margProb
  rw [Finset.mul_sum]
  constructor
  · push_cast
    apply Finset.sum_le_sum
    intro z hz
    have hln := lnNegProbBounds_sound (hpos z hz) hD
    have hrew : (D19 : ℝ) * (ONE : ℝ) * -((margCount f z : ℝ) / (D19 : ℝ) *
        Real.log ((margCount f z : ℝ) / (D19 : ℝ))) =
        (margCount f z : ℝ) * ((ONE : ℝ) * (-Real.log ((margCount f z : ℝ) / (D19 : ℝ)))) := by
      field_simp
    rw [hrew]
    exact mul_le_mul_of_nonneg_left hln.1 (by positivity)
  · push_cast
    apply Finset.sum_le_sum
    intro z hz
    have hln := lnNegProbBounds_sound (hpos z hz) hD
    have hrew : (D19 : ℝ) * (ONE : ℝ) * -((margCount f z : ℝ) / (D19 : ℝ) *
        Real.log ((margCount f z : ℝ) / (D19 : ℝ))) =
        (margCount f z : ℝ) * ((ONE : ℝ) * (-Real.log ((margCount f z : ℝ) / (D19 : ℝ)))) := by
      field_simp
    rw [hrew]
    exact mul_le_mul_of_nonneg_left hln.2 (by positivity)

@[expose] public def HX_bounds : ℤ × ℤ := margEntropyBounds valsX Prod.fst
@[expose] public def HS_bounds : ℤ × ℤ := margEntropyBounds valsS (fun p => p.1 + p.2)
@[expose] public def HD_bounds : ℤ × ℤ := margEntropyBounds valsD (fun p => p.1 - p.2)

public lemma valsX_pos : ∀ z ∈ valsX, 0 < margCount Prod.fst z := by decide
public lemma valsS_pos : ∀ z ∈ valsS, 0 < margCount (fun p => p.1 + p.2) z := by decide
public lemma valsD_pos : ∀ z ∈ valsD, 0 < margCount (fun p => p.1 - p.2) z := by decide

public lemma entropy_max_pos_int : 0 < max HX_bounds.2 HS_bounds.2 := by decide

public lemma entropy_ratio_int_cert :
    (CLAIMED_NUM : ℤ) * max HX_bounds.2 HS_bounds.2 < (CLAIMED_DEN : ℤ) * HD_bounds.1 := by
  decide

/-- **Main Theorem (`C_3b v2` Certified 290-Digit Lower Bound).**
For the explicit 19-point symmetric rational law `(X, Y)` on `ℤ²` with denominator `10^300`,
`H(X - Y) / max(H(X), H(Y), H(X + Y)) > N_290 / 10^290`. -/
public theorem c3b_v2_certified_lower_bound :
    (CLAIMED_NUM : ℝ) / (CLAIMED_DEN : ℝ) < H_D / max H_X (max H_Y H_S) := by
  rw [← H_X_eq_H_Y, ← max_assoc, max_self]
  have hX := margEntropyBounds_sound valsX Prod.fst valsX_pos
  have hS := margEntropyBounds_sound valsS (fun p => p.1 + p.2) valsS_pos
  have hD := margEntropyBounds_sound valsD (fun p => p.1 - p.2) valsD_pos
  have hscale : (0 : ℝ) < (D19 : ℝ) * (ONE : ℝ) := by unfold D19 ONE; positivity
  have hmax_hi : (D19 : ℝ) * (ONE : ℝ) * max H_X H_S ≤ (max HX_bounds.2 HS_bounds.2 : ℝ) := by
    rw [mul_max_of_nonneg _ _ hscale.le]
    push_cast
    exact max_le_max hX.2 hS.2
  have hmax_pos : 0 < max H_X H_S := by
    have hX_pos_int : (0 : ℤ) < HX_bounds.1 := by decide
    have hX_pos_real : (0 : ℝ) < (HX_bounds.1 : ℝ) := by exact_mod_cast hX_pos_int
    have hX_lo : (HX_bounds.1 : ℝ) ≤ (D19 : ℝ) * (ONE : ℝ) * H_X := hX.1
    have hHX_pos : 0 < H_X := by nlinarith
    exact lt_of_lt_of_le hHX_pos (le_max_left _ _)
  have hcert : (CLAIMED_NUM : ℝ) * (max HX_bounds.2 HS_bounds.2 : ℝ) <
      (CLAIMED_DEN : ℝ) * (HD_bounds.1 : ℝ) := by
    exact_mod_cast entropy_ratio_int_cert
  have hDEN : (0 : ℝ) < (CLAIMED_DEN : ℝ) := by unfold CLAIMED_DEN; positivity
  rw [div_lt_div_iff₀ hDEN hmax_pos]
  have hnum_nonneg : (0 : ℝ) ≤ (CLAIMED_NUM : ℝ) := by positivity
  have h1 : (CLAIMED_NUM : ℝ) * ((D19 : ℝ) * (ONE : ℝ) * max H_X H_S) ≤
      (CLAIMED_NUM : ℝ) * (max HX_bounds.2 HS_bounds.2 : ℝ) :=
    mul_le_mul_of_nonneg_left hmax_hi hnum_nonneg
  have h2 : (CLAIMED_DEN : ℝ) * (HD_bounds.1 : ℝ) ≤
      (CLAIMED_DEN : ℝ) * ((D19 : ℝ) * (ONE : ℝ) * H_D) :=
    mul_le_mul_of_nonneg_left hD.1 hDEN.le
  have h3 : (CLAIMED_NUM : ℝ) * ((D19 : ℝ) * (ONE : ℝ) * max H_X H_S) <
      (CLAIMED_DEN : ℝ) * ((D19 : ℝ) * (ONE : ℝ) * H_D) := by linarith
  have h4 : (D19 : ℝ) * (ONE : ℝ) * ((CLAIMED_NUM : ℝ) * max H_X H_S) <
      (D19 : ℝ) * (ONE : ℝ) * (H_D * (CLAIMED_DEN : ℝ)) := by linarith
  exact lt_of_mul_lt_mul_left h4 hscale.le

end PalomarBase.C_3b_v2

