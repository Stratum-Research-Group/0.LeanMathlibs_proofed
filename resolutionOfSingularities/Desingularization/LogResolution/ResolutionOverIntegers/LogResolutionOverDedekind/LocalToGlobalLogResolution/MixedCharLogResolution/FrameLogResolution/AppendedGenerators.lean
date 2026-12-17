import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.IsUnitInMonomialCalculus
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SplitChartBlowup

open Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates

theorem castAdd_ne_natAdd {r₁ b : ℕ} (i : Fin r₁) (j : Fin b) : Fin.castAdd b i ≠ Fin.natAdd r₁ j := by
  intro h
  have := congrArg Fin.val h
  simp at this
  omega

theorem natAdd_ne_natAdd {r₁ b : ℕ} {j j' : Fin b} (h : j' ≠ j) : Fin.natAdd r₁ j' ≠ Fin.natAdd r₁ j := by
  intro h'
  apply h
  ext
  have := congrArg Fin.val h'
  simp at this
  omega

section
variable {r₁ b : ℕ}

theorem single_natAdd_mem {Q : AddSubmonoid (Fin (r₁ + b) → ℤ)} {Q₁ : AddSubmonoid (Fin r₁ → ℤ)} (h : IsProdNatOrthant Q Q₁)
    (j : Fin b) {n : ℤ} (hn : 0 ≤ n) : (Pi.single (Fin.natAdd r₁ j) n : Fin (r₁ + b) → ℤ) ∈ Q := by
  rw [h]
  refine ⟨?_, fun j' => ?_⟩
  · have : (fun i => (Pi.single (Fin.natAdd r₁ j) n : Fin (r₁ + b) → ℤ) (Fin.castAdd b i)) = 0 := by
      funext i
      simp [castAdd_ne_natAdd]
    rw [this]
    exact Q₁.zero_mem
  · by_cases hj : j' = j
    · subst hj
      simp [hn]
    · simp [natAdd_ne_natAdd hj]

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem apply_natAdd_eq_zero_of_isUnitIn_of_mem {R : Subalgebra k K} {Q : AddSubmonoid (Fin (r₁ + b) → ℤ)} {Q₁ : AddSubmonoid (Fin r₁ → ℤ)}
    (h : IsProdNatOrthant Q Q₁) {e : Fin (r₁ + b) → Kˣ} (hmem : ∀ q ∈ Q, unitMonomial e q ∈ R) {q : Fin (r₁ + b) → ℤ}
    (hq : q ∈ Q) (hu : IsUnitIn R (unitMonomial e q)) {j : Fin b} (hj : ((e (Fin.natAdd r₁ j) : Kˣ) : K) ∈ nonUnitsIn R) :
    q (Fin.natAdd r₁ j) = 0 := by
  have hn : 0 ≤ q (Fin.natAdd r₁ j) := ((h q).1 hq).2 j
  have hε : (Pi.single (Fin.natAdd r₁ j) (q (Fin.natAdd r₁ j)) : Fin (r₁ + b) → ℤ) ∈ Q :=
    single_natAdd_mem h j hn
  have hqε : q - Pi.single (Fin.natAdd r₁ j) (q (Fin.natAdd r₁ j)) ∈ Q := by
    rw [h]
    refine ⟨?_, fun j' => ?_⟩
    · have : (fun i => (q - (Pi.single (Fin.natAdd r₁ j) (q (Fin.natAdd r₁ j)) : Fin (r₁ + b) → ℤ))
          (Fin.castAdd b i)) = fun i => q (Fin.castAdd b i) := by
        funext i
        simp [castAdd_ne_natAdd]
      rw [this]
      exact ((h q).1 hq).1
    · by_cases hj' : j' = j
      · subst hj'
        simp
      · simp [natAdd_ne_natAdd hj']
        exact ((h q).1 hq).2 j'
  have hsplit : unitMonomial e q = unitMonomial e (Pi.single (Fin.natAdd r₁ j) (q (Fin.natAdd r₁ j))) *
      unitMonomial e (q - Pi.single (Fin.natAdd r₁ j) (q (Fin.natAdd r₁ j))) := by
    rw [← unitMonomial_add]
    congr 1
    abel
  have hεu := isUnitIn_of_isUnitIn_mul_left (hmem _ hε) (hmem _ hqε) (hsplit ▸ hu)
  rw [unitMonomial_single] at hεu
  by_contra hne
  have hpos : 0 < q (Fin.natAdd r₁ j) := lt_of_le_of_ne hn (Ne.symm hne)
  have e1 : ((e (Fin.natAdd r₁ j) : Kˣ) : K) ^ q (Fin.natAdd r₁ j) =
      ((e (Fin.natAdd r₁ j) : Kˣ) : K) ^ (q (Fin.natAdd r₁ j)).toNat := by
    rw [← zpow_natCast, Int.toNat_of_nonneg hn]
  rw [e1] at hεu
  exact not_isUnitIn_pow_of_mem_nonUnitsIn hj (by omega) hεu

theorem apply_natAdd_eq_zero_of_isUnitIn {R : Subalgebra k K} {Q : AddSubmonoid (Fin (r₁ + b) → ℤ)} {Q₁ : AddSubmonoid (Fin r₁ → ℤ)}
    (h : IsProdNatOrthant Q Q₁) {e : Fin (r₁ + b) → Kˣ} (hmem : ∀ q ∈ Q, unitMonomial e q ∈ R)
    (hshift : ∀ x, IsUnitIn R (unitMonomial e x) → ∃ f ∈ Q, IsUnitIn R (unitMonomial e f) ∧ x + f ∈ Q)
    {x : Fin (r₁ + b) → ℤ} (hu : IsUnitIn R (unitMonomial e x)) {j : Fin b}
    (hj : ((e (Fin.natAdd r₁ j) : Kˣ) : K) ∈ nonUnitsIn R) : x (Fin.natAdd r₁ j) = 0 := by
  obtain ⟨f, hf, hfu, hxf⟩ := hshift x hu
  have h1 := apply_natAdd_eq_zero_of_isUnitIn_of_mem h hmem hxf (by rw [unitMonomial_add]; exact isUnitIn_mul hu hfu) hj
  have h2 := apply_natAdd_eq_zero_of_isUnitIn_of_mem h hmem hf hfu hj
  simp only [Pi.add_apply] at h1
  omega

end

section
variable {r₁ b n m' : ℕ}

def appendedGenerators (t : Fin n → Fin r₁ → ℤ) (eB : Fin m' → Fin b) : Fin (n + m') → Fin (r₁ + b) → ℤ :=
  Fin.append (fun i => Fin.append (t i) (0 : Fin b → ℤ)) (fun k => Pi.single (Fin.natAdd r₁ (eB k)) (1 : ℤ))

theorem sum_smul_appendedGenerators_castAdd (t : Fin n → Fin r₁ → ℤ) (eB : Fin m' → Fin b) (c : Fin (n + m') → ℕ) (x : Fin r₁) :
    (∑ i, c i • appendedGenerators t eB i) (Fin.castAdd b x) = (∑ i, c (Fin.castAdd m' i) • t i) x := by
  rw [Fin.sum_univ_add]
  simp [appendedGenerators, Finset.sum_apply, castAdd_ne_natAdd]

theorem sum_smul_appendedGenerators_natAdd (t : Fin n → Fin r₁ → ℤ) (eB : Fin m' → Fin b) (c : Fin (n + m') → ℕ) (j : Fin b) :
    (∑ i, c i • appendedGenerators t eB i) (Fin.natAdd r₁ j) = ∑ k, if j = eB k then (c (Fin.natAdd n k) : ℤ) else 0 := by
  rw [Fin.sum_univ_add]
  simp [appendedGenerators, Finset.sum_apply, Pi.single_apply]

theorem sum_smul_appendedGenerators_natAdd_of_injective (t : Fin n → Fin r₁ → ℤ) {eB : Fin m' → Fin b} (hinj : Function.Injective eB)
    (c : Fin (n + m') → ℕ) (k₀ : Fin m') :
    (∑ i, c i • appendedGenerators t eB i) (Fin.natAdd r₁ (eB k₀)) = c (Fin.natAdd n k₀) := by
  rw [sum_smul_appendedGenerators_natAdd, Finset.sum_eq_single k₀]
  · simp
  · intro k _ hk
    rw [if_neg]
    exact fun h => hk (hinj h.symm)
  · intro h
    exact absurd (Finset.mem_univ k₀) h

end

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SplitChartBlowup
