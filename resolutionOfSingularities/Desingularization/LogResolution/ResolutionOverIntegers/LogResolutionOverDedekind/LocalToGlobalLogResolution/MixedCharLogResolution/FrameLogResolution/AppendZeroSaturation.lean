import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.SplitChartProperties
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.UnitMonomialSpans
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.SaturationProdSplit
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SplitChartBlowup
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.MonoidAdjoinDifferences
universe u

section
variable {r₁ b : ℕ}

def appendZero (b : ℕ) (q : Fin r₁ → ℤ) : Fin (r₁ + b) → ℤ := Fin.append q 0

@[simp] theorem appendZero_castAdd (q : Fin r₁ → ℤ) (i : Fin r₁) : appendZero b q (Fin.castAdd b i) = q i :=
  Fin.append_left _ _ _

@[simp] theorem appendZero_natAdd (q : Fin r₁ → ℤ) (j : Fin b) : appendZero b q (Fin.natAdd r₁ j) = 0 := by
  simp [appendZero, Fin.append_right]

theorem appendZero_sub (q q' : Fin r₁ → ℤ) : appendZero b (q - q') = appendZero b q - appendZero b q' := by
  funext x
  refine Fin.addCases (fun i => ?_) (fun j => ?_) x <;> simp

theorem appendZero_nsmul (n : ℕ) (q : Fin r₁ → ℤ) : appendZero b (n • q) = n • appendZero b q := by
  funext x
  refine Fin.addCases (fun i => ?_) (fun j => ?_) x <;> simp

theorem appendZero_comp_castAdd (q : Fin r₁ → ℤ) : (fun i => appendZero b q (Fin.castAdd b i)) = q := by
  funext i
  simp

theorem appendZero_mem_iff {Q : AddSubmonoid (Fin (r₁ + b) → ℤ)} {Q₁ : AddSubmonoid (Fin r₁ → ℤ)} (h : IsProdNatOrthant Q Q₁)
    (q : Fin r₁ → ℤ) : appendZero b q ∈ Q ↔ q ∈ Q₁ := by
  rw [h, appendZero_comp_castAdd]
  simp

theorem sub_appendZero_mem_of_isProdNatOrthant {Q : AddSubmonoid (Fin (r₁ + b) → ℤ)} {Q₁ : AddSubmonoid (Fin r₁ → ℤ)} (h : IsProdNatOrthant Q Q₁)
    {q : Fin (r₁ + b) → ℤ} (hq : ∀ j, 0 ≤ q (Fin.natAdd r₁ j)) :
    q - appendZero b (fun i => q (Fin.castAdd b i)) ∈ Q := by
  rw [h]
  refine ⟨?_, fun j => by simpa using hq j⟩
  have : (fun i => (q - appendZero b (fun i => q (Fin.castAdd b i))) (Fin.castAdd b i)) = 0 := by
    funext i
    simp
  rw [this]
  exact Q₁.zero_mem

theorem mem_closure_union_finset_iff {r : ℕ} (Q : AddSubmonoid (Fin r → ℤ)) (T : Finset (Fin r → ℤ)) (x : Fin r → ℤ) :
    x ∈ AddSubmonoid.closure ((Q : Set (Fin r → ℤ)) ∪ (T : Set (Fin r → ℤ))) ↔
      ∃ a ∈ Q, ∃ c : (Fin r → ℤ) → ℕ, x = a + ∑ t ∈ T, c t • t := by
  rw [AddSubmonoid.closure_union, AddSubmonoid.closure_eq, AddSubmonoid.mem_sup]
  constructor
  · rintro ⟨a, ha, z, hz, rfl⟩
    obtain ⟨c, -, hc⟩ := AddSubmonoid.mem_closure_finset.1 hz
    exact ⟨a, ha, c, by rw [hc]⟩
  · rintro ⟨a, ha, c, rfl⟩
    refine ⟨a, ha, _, ?_, rfl⟩
    exact AddSubmonoid.sum_mem _ fun t ht =>
      AddSubmonoid.nsmul_mem _ (AddSubmonoid.subset_closure (Finset.mem_coe.2 ht)) _

theorem mem_saturation_closure_union_iff {r : ℕ} (Q : AddSubmonoid (Fin r → ℤ)) (T : Finset (Fin r → ℤ)) (x : Fin r → ℤ) :
    x ∈ Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.saturation (AddSubmonoid.closure ((Q : Set (Fin r → ℤ)) ∪ (T : Set (Fin r → ℤ)))) ↔ x ∈ saturationAdd Q T := by
  rw [Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.mem_saturation]
  constructor
  · rintro ⟨n, hn, h⟩
    obtain ⟨a, ha, c, hc⟩ := (mem_closure_union_finset_iff Q T _).1 h
    exact ⟨n, hn, a, ha, c, hc⟩
  · rintro ⟨n, hn, a, ha, c, hc⟩
    exact ⟨n, hn, (mem_closure_union_finset_iff Q T _).2 ⟨a, ha, c, hc⟩⟩

theorem isProdNatOrthant_saturation_monoidAdjoinDifferences {Q : AddSubmonoid (Fin (r₁ + b) → ℤ)} {Q₁ : AddSubmonoid (Fin r₁ → ℤ)} (h : IsProdNatOrthant Q Q₁)
    {Γ : Set (Fin r₁ → ℤ)} (hΓf : Γ.Finite) (q₀ : Fin r₁ → ℤ) :
    IsProdNatOrthant (Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.saturation (monoidAdjoinDifferences Q (appendZero b '' Γ) (appendZero b q₀))) (Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.saturation (monoidAdjoinDifferences Q₁ Γ q₀)) := by
  classical
  set T₁ : Finset (Fin r₁ → ℤ) := hΓf.toFinset.image (fun q => q - q₀) with hT₁
  set T : Finset (Fin (r₁ + b) → ℤ) := T₁.image (appendZero b) with hT
  have hc₁ : (fun q => q - q₀) '' Γ = (T₁ : Set (Fin r₁ → ℤ)) := by
    rw [hT₁, Finset.coe_image, Set.Finite.coe_toFinset]
  have hc : (fun q => q - appendZero b q₀) '' (appendZero b '' Γ) = (T : Set (Fin (r₁ + b) → ℤ)) := by
    rw [hT, Finset.coe_image, ← hc₁, Set.image_image, Set.image_image]
    exact Set.image_congr fun q _ => (appendZero_sub q q₀).symm
  have hres : T.image (fun t i => t (Fin.castAdd b i)) = T₁ := by
    rw [hT, Finset.image_image]
    conv_rhs => rw [← Finset.image_id (s := T₁)]
    exact Finset.image_congr fun q _ => appendZero_comp_castAdd q
  intro q
  unfold monoidAdjoinDifferences
  rw [hc, hc₁, mem_saturation_closure_union_iff, mem_saturation_closure_union_iff, saturationAddProdSplit Q Q₁ T h ?_, hres]
  intro t ht j
  obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 ht
  simp

end

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]
variable {r₁ b : ℕ}

theorem unitMonomial_appendZero (e : Fin (r₁ + b) → Kˣ) (q : Fin r₁ → ℤ) :
    unitMonomial e (appendZero b q) = unitMonomial (fun i => e (Fin.castAdd b i)) q := by
  simp only [unitMonomial, Fin.prod_univ_add, appendZero_castAdd, appendZero_natAdd, zpow_zero, Finset.prod_const_one, mul_one]

theorem adjoin_union_unitMonomial_eq_of_isProdNatOrthant {A₂ : Subalgebra k K} {Q Q' : AddSubmonoid (Fin (r₁ + b) → ℤ)}
    {Q₁ Q₁' : AddSubmonoid (Fin r₁ → ℤ)} (e : Fin (r₁ + b) → Kˣ) (hQ : IsProdNatOrthant Q Q₁) (hQ' : IsProdNatOrthant Q' Q₁')
    (hQA : ∀ q ∈ Q, unitMonomial e q ∈ A₂) :
    Algebra.adjoin k ((A₂ : Set K) ∪ {f | ∃ q ∈ Q₁', f = unitMonomial (fun i => e (Fin.castAdd b i)) q}) =
      Algebra.adjoin k ((A₂ : Set K) ∪ {f | ∃ q ∈ Q', f = unitMonomial e q}) := by
  apply le_antisymm
  · refine Algebra.adjoin_le ?_
    rintro x (hx | ⟨q, hq, rfl⟩)
    · exact Algebra.subset_adjoin (Or.inl hx)
    · refine Algebra.subset_adjoin (Or.inr ⟨appendZero b q, (appendZero_mem_iff hQ' q).2 hq, ?_⟩)
      rw [unitMonomial_appendZero]
  · refine Algebra.adjoin_le ?_
    rintro x (hx | ⟨q, hq, rfl⟩)
    · exact Algebra.subset_adjoin (Or.inl hx)
    · have hq' := (hQ' q).1 hq
      set q₁ : Fin r₁ → ℤ := fun i => q (Fin.castAdd b i)
      have hz := sub_appendZero_mem_of_isProdNatOrthant hQ hq'.2
      have hsplit : q = appendZero b q₁ + (q - appendZero b q₁) := by abel
      rw [hsplit, unitMonomial_add, unitMonomial_appendZero]
      refine Subalgebra.mul_mem _ (Algebra.subset_adjoin (Or.inr ⟨q₁, hq'.1, rfl⟩)) ?_
      exact Algebra.subset_adjoin (Or.inl (hQA _ hz))

end

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SplitChartBlowup
