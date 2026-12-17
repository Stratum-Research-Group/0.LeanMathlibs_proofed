import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.Localization.AtPrime.Basic

open IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.FormallySmoothRegularity

variable (k : Type u) [Field k] (n : ℕ)

noncomputable def spanVariablesBelow (j : ℕ) : Ideal (MvPolynomial (Fin n) k) :=
  Ideal.span (MvPolynomial.X '' {i : Fin n | (i : ℕ) < j})

noncomputable def zeroVariablesBelow (j : ℕ) : MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin n) k :=
  MvPolynomial.aeval (fun i => if (i : ℕ) < j then 0 else MvPolynomial.X i)

theorem sub_zeroVariablesBelow_mem (j : ℕ) (f : MvPolynomial (Fin n) k) : f - zeroVariablesBelow k n j f ∈ spanVariablesBelow k n j := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [zeroVariablesBelow]
  | add f g hf hg =>
    have e : (f + g) - zeroVariablesBelow k n j (f + g) = (f - zeroVariablesBelow k n j f) + (g - zeroVariablesBelow k n j g) := by
      rw [map_add]; ring
    rw [e]
    exact Ideal.add_mem _ hf hg
  | mul_X f i hf =>
    have h1 : MvPolynomial.X i - zeroVariablesBelow k n j (MvPolynomial.X i) ∈ spanVariablesBelow k n j := by
      simp only [zeroVariablesBelow, MvPolynomial.aeval_X]
      split_ifs with h
      · rw [sub_zero]; exact Ideal.subset_span ⟨i, h, rfl⟩
      · simp
    have e : f * MvPolynomial.X i - zeroVariablesBelow k n j (f * MvPolynomial.X i) =
        (f - zeroVariablesBelow k n j f) * MvPolynomial.X i +
          zeroVariablesBelow k n j f * (MvPolynomial.X i - zeroVariablesBelow k n j (MvPolynomial.X i)) := by
      rw [map_mul]; ring
    rw [e]
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hf) (Ideal.mul_mem_left _ _ h1)

theorem ker_zeroVariablesBelow (j : ℕ) : RingHom.ker (zeroVariablesBelow k n j) = spanVariablesBelow k n j := by
  apply le_antisymm
  · intro f hf
    have h := sub_zeroVariablesBelow_mem k n j f
    rwa [RingHom.mem_ker.mp hf, sub_zero] at h
  · rw [spanVariablesBelow, Ideal.span_le]
    rintro _ ⟨i, hi, rfl⟩
    simp only [Set.mem_ofPred_eq] at hi
    simp [zeroVariablesBelow, hi]

theorem spanVariablesBelow_isPrime (j : ℕ) : (spanVariablesBelow k n j).IsPrime := by
  rw [← ker_zeroVariablesBelow]
  exact RingHom.ker_isPrime _

theorem spanVariablesBelow_lt_succ (j : ℕ) (hj : j < n) : spanVariablesBelow k n j < spanVariablesBelow k n (j + 1) := by
  refine lt_of_le_of_ne (Ideal.span_mono (Set.image_mono fun i (hi : (i : ℕ) < j) =>
    show (i : ℕ) < j + 1 by omega)) ?_
  intro h
  have hmem : MvPolynomial.X (⟨j, hj⟩ : Fin n) ∈ spanVariablesBelow k n (j + 1) :=
    Ideal.subset_span ⟨⟨j, hj⟩, by simp, rfl⟩
  rw [← h, ← ker_zeroVariablesBelow, RingHom.mem_ker] at hmem
  simp [zeroVariablesBelow] at hmem

theorem le_height_spanVariablesBelow (j : ℕ) (hj : j ≤ n) : (j : ℕ∞) ≤ (spanVariablesBelow k n j).height := by
  induction j with
  | zero => simp
  | succ j ih =>
    have := spanVariablesBelow_isPrime k n (j + 1)
    have := spanVariablesBelow_isPrime k n j
    have h1 := Ideal.height_add_one_le_of_lt_of_isPrime (spanVariablesBelow_lt_succ k n j (by omega))
    have h2 := ih (by omega)
    calc ((j + 1 : ℕ) : ℕ∞) = (j : ℕ∞) + 1 := by push_cast; rfl
      _ ≤ (spanVariablesBelow k n j).height + 1 := by gcongr
      _ ≤ (spanVariablesBelow k n (j + 1)).height := h1

noncomputable abbrev variablesIdeal : Ideal (MvPolynomial (Fin n) k) := spanVariablesBelow k n n

instance instIsPrimeVariablesIdeal : (variablesIdeal k n).IsPrime := spanVariablesBelow_isPrime k n n

abbrev LocalizationAtVariables := Localization.AtPrime (variablesIdeal k n)

theorem le_height_maximalIdeal_localizationAtVariables : (n : ℕ∞) ≤ (maximalIdeal (LocalizationAtVariables k n)).height := by
  rw [← IsLocalization.height_under (variablesIdeal k n).primeCompl,
    IsLocalization.AtPrime.under_maximalIdeal _ (variablesIdeal k n)]
  exact le_height_spanVariablesBelow k n n le_rfl

noncomputable abbrev evalZero : MvPolynomial (Fin n) k →ₐ[k] k := MvPolynomial.aeval (fun _ => (0 : k))

theorem zeroVariablesBelow_self_eq_algebraMap_evalZero (f : MvPolynomial (Fin n) k) : zeroVariablesBelow k n n f = algebraMap k _ (evalZero k n f) := by
  have h : zeroVariablesBelow k n n = (Algebra.ofId k (MvPolynomial (Fin n) k)).comp (evalZero k n) :=
    MvPolynomial.algHom_ext fun i => by simp [zeroVariablesBelow]
  rw [h]
  rfl

theorem mem_variablesIdeal_iff (f : MvPolynomial (Fin n) k) : f ∈ variablesIdeal k n ↔ evalZero k n f = 0 := by
  rw [variablesIdeal, ← ker_zeroVariablesBelow, RingHom.mem_ker, zeroVariablesBelow_self_eq_algebraMap_evalZero]
  exact ⟨fun h => (algebraMap k (MvPolynomial (Fin n) k)).injective (by rw [h, map_zero]),
    fun h => by rw [h, map_zero]⟩

noncomputable def evalZeroLocalization : LocalizationAtVariables k n →+* k :=
  IsLocalization.lift (M := (variablesIdeal k n).primeCompl) (g := (evalZero k n : MvPolynomial (Fin n) k →+* k)) (by
    rintro ⟨y, hy⟩
    exact isUnit_iff_ne_zero.mpr fun h => hy ((mem_variablesIdeal_iff k n y).mpr h))

theorem evalZeroLocalization_algebraMap (f : MvPolynomial (Fin n) k) : evalZeroLocalization k n (algebraMap _ (LocalizationAtVariables k n) f) = evalZero k n f :=
  IsLocalization.lift_eq _ f

theorem ker_evalZeroLocalization : RingHom.ker (evalZeroLocalization k n) = maximalIdeal (LocalizationAtVariables k n) := by
  have hne : RingHom.ker (evalZeroLocalization k n) ≠ ⊤ := by
    rw [Ne, Ideal.eq_top_iff_one, RingHom.mem_ker, map_one]
    exact one_ne_zero
  refine le_antisymm (IsLocalRing.le_maximalIdeal hne) ?_
  rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_le_iff_le_comap]
  intro f hf
  rw [Ideal.mem_comap, RingHom.mem_ker, evalZeroLocalization_algebraMap]
  exact (mem_variablesIdeal_iff k n f).mp hf

theorem maximalIdeal_localizationAtVariables_eq_span : maximalIdeal (LocalizationAtVariables k n) =
    Ideal.span (Set.range fun i : Fin n =>
      algebraMap (MvPolynomial (Fin n) k) (LocalizationAtVariables k n) (MvPolynomial.X i)) := by
  rw [← Localization.AtPrime.map_eq_maximalIdeal]
  show Ideal.map _ (Ideal.span (MvPolynomial.X '' {i : Fin n | (i : ℕ) < n})) = _
  rw [Ideal.map_span, ← Set.image_comp]
  congr 1
  ext y
  simp [Fin.is_lt]

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.FormallySmoothRegularity
