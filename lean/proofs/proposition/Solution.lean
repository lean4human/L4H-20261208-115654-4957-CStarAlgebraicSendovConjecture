import Target
import Mathlib.Data.Fin.VecNotation
import Mathlib.Topology.ContinuousMap.ContinuousSqrt
import Mathlib.Topology.UnitInterval

open scoped BigOperators ComplexOrder

universe u

private abbrev SendovInterval := ULift.{u} unitInterval

private noncomputable def sendovParameter (x : SendovInterval) : ℝ :=
  2 * (x.down : ℝ) - 1

private theorem sendovParameter_bounds (x : SendovInterval) :
    -1 ≤ sendovParameter x ∧ sendovParameter x ≤ 1 := by
  have h := x.down.property
  change 0 ≤ (x.down : ℝ) ∧ (x.down : ℝ) ≤ 1 at h
  unfold sendovParameter
  constructor <;> linarith [h.1, h.2]

private theorem sendovParameter_continuous : Continuous (sendovParameter : SendovInterval → ℝ) :=
  (continuous_const.mul (continuous_subtype_val.comp continuous_uliftDown)).sub continuous_const

private noncomputable def sendovRealMap {f : SendovInterval → ℝ} (hf : Continuous f) :
    C(SendovInterval, ℂ) :=
  ⟨fun x => (f x : ℂ), Complex.continuous_ofReal.comp hf⟩

private noncomputable def sendovCubicRoots : Fin 3 → C(SendovInterval, ℂ) :=
  ![sendovRealMap sendovParameter_continuous, -1, 1]

private noncomputable def sendovCriticalReal (s t : ℝ) : ℝ :=
  (t + s * Real.sqrt (t ^ 2 + 3)) / 3

private theorem sendovCritical_continuous (s : ℝ) :
    Continuous fun x : SendovInterval.{u} => sendovCriticalReal s (sendovParameter x) := by
  unfold sendovCriticalReal
  have h : Continuous (sendovParameter : SendovInterval.{u} → ℝ) := sendovParameter_continuous
  exact (h.add (continuous_const.mul ((h.pow 2).add continuous_const).sqrt)).div_const 3

private theorem sendovCritical_bounds {s t : ℝ} (hsl : -1 ≤ s) (hsu : s ≤ 1)
    (htl : -1 ≤ t) (htu : t ≤ 1) :
    -1 ≤ sendovCriticalReal s t ∧ sendovCriticalReal s t ≤ 1 := by
  have hrad : 0 ≤ t ^ 2 + 3 := by positivity
  have hsqrt := Real.sq_sqrt hrad
  have hsqrt0 := Real.sqrt_nonneg (t ^ 2 + 3)
  have ht2 : t ^ 2 ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr htu) (by linarith : 0 ≤ t + 1)]
  have hsqrt2 : Real.sqrt (t ^ 2 + 3) ≤ 2 := by nlinarith [sq_nonneg (Real.sqrt (t ^ 2 + 3) - 2)]
  have hlo := mul_le_mul_of_nonneg_right hsl hsqrt0
  have hhi := mul_le_mul_of_nonneg_right hsu hsqrt0
  unfold sendovCriticalReal
  constructor <;> linarith

private theorem sendovDisc_real {f : SendovInterval → ℝ} (hf : Continuous f)
    (h : ∀ x, -1 ≤ f x ∧ f x ≤ 1) :
    cstarSendovUnitDisc 0 (sendovRealMap hf) := by
  rw [cstarSendovUnitDisc, sub_zero, ContinuousMap.le_def]
  intro x
  change (f x : ℂ) * star (f x : ℂ) ≤ 1
  rw [show star (f x : ℂ) = (f x : ℂ) by simp, ← Complex.ofReal_mul,
    ← Complex.ofReal_one, Complex.real_le_real]
  nlinarith [mul_nonneg (sub_nonneg.mpr (h x).2) (by linarith [(h x).1] : 0 ≤ f x + 1)]

private theorem sendovCubic_eval (z : C(SendovInterval, ℂ)) (x : SendovInterval) :
    cstarSendovDerivative sendovCubicRoots z x =
      3 * (z x) ^ 2 - 2 * (sendovParameter x : ℂ) * z x - 1 := by
  rw [cstarSendovDerivative, Fin.sum_univ_three]
  rw [show (List.ofFn fun i => z - sendovCubicRoots i) =
    [z - sendovRealMap sendovParameter_continuous, z - (-1), z - 1] from rfl]
  change (((z - (-1)) * ((z - 1) * 1) +
    (z - sendovRealMap sendovParameter_continuous) * ((z - 1) * 1) +
    (z - sendovRealMap sendovParameter_continuous) * ((z - (-1)) * 1))) x = _
  simp only [mul_one, sub_neg_eq_add, ContinuousMap.add_apply, ContinuousMap.sub_apply,
    ContinuousMap.mul_apply, ContinuousMap.one_apply]
  change (z x + 1) * (z x - 1) + (z x - (sendovParameter x : ℂ)) * (z x - 1) +
    (z x - (sendovParameter x : ℂ)) * (z x + 1) = _
  ring

private noncomputable def sendovCriticalRoots : Fin 2 → C(SendovInterval.{u}, ℂ) :=
  ![sendovRealMap (sendovCritical_continuous (-1)), sendovRealMap (sendovCritical_continuous 1)]

private theorem sendovCubic_factorization (z : C(SendovInterval.{u}, ℂ)) :
    cstarSendovDerivative sendovCubicRoots z =
      3 * (z - sendovCriticalRoots 0) * (z - sendovCriticalRoots 1) := by
  apply ContinuousMap.ext
  intro x
  rw [sendovCubic_eval]
  let t := sendovParameter x
  change 3 * (z x) ^ 2 - 2 * (t : ℂ) * z x - 1 =
    3 * (z x - (sendovCriticalReal (-1) t : ℂ)) * (z x - (sendovCriticalReal 1 t : ℂ))
  have hrad : 0 ≤ t ^ 2 + 3 := by positivity
  have hsqrt : (Real.sqrt (t ^ 2 + 3) : ℂ) ^ 2 = (t : ℂ) ^ 2 + 3 := by
    exact_mod_cast Real.sq_sqrt hrad
  simp only [sendovCriticalReal]
  push_cast
  linear_combination hsqrt / 3

private theorem sendovWeights {f : SendovInterval → ℝ} (hf : Continuous f)
    (h : ∀ x, -1 ≤ f x ∧ f x ≤ 1) :
    cstarSendovRootCondition sendovCubicRoots (sendovRealMap hf) := by
  let wMinus := sendovRealMap (f := fun x => (1 - f x) / 2) (by fun_prop)
  let wPlus := sendovRealMap (f := fun x => (1 + f x) / 2) (by fun_prop)
  refine ⟨![0, wMinus, wPlus], ?_, ?_, ?_⟩
  · intro j
    fin_cases j
    · exact le_rfl
    · rw [ContinuousMap.le_def]
      intro x
      change (0 : ℂ) ≤ (((1 - f x) / 2 : ℝ) : ℂ)
      rw [← Complex.ofReal_zero, Complex.real_le_real]
      linarith [(h x).2]
    · rw [ContinuousMap.le_def]
      intro x
      change (0 : ℂ) ≤ (((1 + f x) / 2 : ℝ) : ℂ)
      rw [← Complex.ofReal_zero, Complex.real_le_real]
      linarith [(h x).1]
  · apply ContinuousMap.ext
    intro x
    rw [Fin.sum_univ_three]
    change (f x : ℂ) = (0 : ℂ) * (sendovParameter x : ℂ) +
      (((1 - f x) / 2 : ℝ) : ℂ) * (-1) + (((1 + f x) / 2 : ℝ) : ℂ) * 1
    push_cast
    ring
  · apply ContinuousMap.ext
    intro x
    rw [Fin.sum_univ_three]
    change (0 : ℂ) + (((1 - f x) / 2 : ℝ) : ℂ) + (((1 + f x) / 2 : ℝ) : ℂ) = 1
    push_cast
    ring

private theorem sendovCritical_admissible (s : ℝ) (hsl : -1 ≤ s) (hsu : s ≤ 1) :
    let b := sendovRealMap (sendovCritical_continuous.{u} s)
    cstarSendovUnitDisc 0 b ∧ cstarSendovRootCondition sendovCubicRoots b := by
  intro b
  have hb x := sendovCritical_bounds hsl hsu (sendovParameter_bounds x).1 (sendovParameter_bounds x).2
  exact ⟨sendovDisc_real _ hb, sendovWeights _ hb⟩

/-- For the cubic with roots `t, -1, 1`, a continuous critical point cannot stay within
unit distance of `t` as `t` runs from `-1` to `1`. -/
private theorem sendovCubicDisproof : ¬ wishpool_target_prop.{u} := by
  intro conjecture
  let b : Fin (3 - 1) → C(SendovInterval.{u}, ℂ) :=
    sendovCriticalRoots
  have ha : ∀ j, cstarSendovUnitDisc 0 (sendovCubicRoots.{u} j) := by
    intro j
    fin_cases j
    · exact sendovDisc_real sendovParameter_continuous sendovParameter_bounds
    · change cstarSendovUnitDisc 0 (-1 : C(SendovInterval, ℂ))
      rw [cstarSendovUnitDisc, sub_zero, ContinuousMap.le_def]
      intro x
      change (-1 : ℂ) * star (-1 : ℂ) ≤ 1
      rw [show star (-1 : ℂ) = -1 by simp, neg_mul_neg, one_mul]
    · change cstarSendovUnitDisc 0 (1 : C(SendovInterval, ℂ))
      simp [cstarSendovUnitDisc]
  have hb : ∀ k, cstarSendovDerivative sendovCubicRoots (b k) = 0 ∧ cstarSendovUnitDisc 0 (b k) ∧
      cstarSendovRootCondition sendovCubicRoots (b k) := by
    intro k
    change Fin 2 at k
    fin_cases k
    · change cstarSendovDerivative sendovCubicRoots (sendovCriticalRoots 0) = 0 ∧ _
      exact ⟨by rw [sendovCubic_factorization, sub_self, mul_zero, zero_mul],
        sendovCritical_admissible (-1) (by norm_num) (by norm_num)⟩
    · change cstarSendovDerivative sendovCubicRoots (sendovCriticalRoots 1) = 0 ∧ _
      exact ⟨by rw [sendovCubic_factorization, sub_self, mul_zero],
        sendovCritical_admissible 1 (by norm_num) (by norm_num)⟩
  obtain ⟨z, hz, hd⟩ := conjecture C(SendovInterval.{u}, ℂ) 3 (by decide)
    sendovCubicRoots b ha hb 0
  let x0 : SendovInterval.{u} := ⟨0⟩
  let x1 : SendovInterval.{u} := ⟨1⟩
  have endpoint0 : sendovParameter x0 = -1 := by
    change 2 * 0 - 1 = (-1 : ℝ)
    norm_num
  have endpoint1 : sendovParameter x1 = 1 := by
    change 2 * 1 - 1 = (1 : ℝ)
    norm_num
  have hDisc (x : SendovInterval.{u}) :
      ((z x).re - sendovParameter x) ^ 2 + (z x).im ^ 2 ≤ 1 := by
    have h := ContinuousMap.le_def.mp hd x
    change (z x - (sendovParameter x : ℂ)) * star (z x - (sendovParameter x : ℂ)) ≤ 1 at h
    have hRe := (Complex.le_def.mp h).1
    simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
      Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero,
      Complex.one_re] at hRe
    nlinarith
  have hz0 : (z x0).re ≤ 0 := by
    have h := hDisc x0
    rw [endpoint0] at h
    nlinarith [sq_nonneg (z x0).re, sq_nonneg (z x0).im]
  have hz1 : 0 ≤ (z x1).re := by
    have h := hDisc x1
    rw [endpoint1] at h
    nlinarith [sq_nonneg (z x1).re, sq_nonneg (z x1).im]
  obtain ⟨x, hx⟩ := intermediate_value_univ x0.down x1.down
    (f := fun y : unitInterval => (z (ULift.up y)).re)
    (Complex.continuous_re.comp (z.continuous.comp continuous_uliftUp)) ⟨hz0, hz1⟩
  let y : SendovInterval.{u} := ⟨x⟩
  have hRe : (z y).re = 0 := hx
  have hEval := congrArg (fun f : C(SendovInterval.{u}, ℂ) => f y) hz
  rw [sendovCubic_eval] at hEval
  have hEq := congrArg Complex.re hEval
  simp only [pow_two, Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.one_re, Complex.re_ofNat, Complex.im_ofNat,
    ContinuousMap.zero_apply, Complex.zero_re, hRe, zero_mul, mul_zero, zero_sub, sub_zero,
    add_zero] at hEq
  nlinarith [sq_nonneg (z y).im]

/-- The universe-polymorphic disproof of the frozen proposition. -/
theorem wishpool_disproof : ¬ wishpool_target_prop := sendovCubicDisproof
