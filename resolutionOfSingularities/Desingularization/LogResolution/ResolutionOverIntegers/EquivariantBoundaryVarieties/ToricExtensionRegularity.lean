import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RegularityOfAdjoinElement
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CubeExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CubeVariety Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricExtensionRegularity IsLocalRing
universe u

namespace ToricExtensionRegularity
section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem spanIn_subset_self {R : Subalgebra k K} {S : Set K} (h : S ⊆ R) : spanIn R S ⊆ (R : Set K) := by
  intro x hx
  have hx' : x ∈ Submodule.span R S := hx
  clear hx
  induction hx' using Submodule.span_induction with
  | mem y hy => exact h hy
  | zero => exact R.zero_mem
  | add a b _ _ ha hb => exact R.add_mem ha hb
  | smul r a _ ha => rw [Subalgebra.smul_def, smul_eq_mul]; exact R.mul_mem r.2 ha

theorem isUnitIn_of_dominates {R S : Subalgebra k K} (hd : Dominates S R) {x : K} (hx : x ∈ R) (hU : IsUnitIn S x) : IsUnitIn R x := by
  by_contra hn
  exact (hd.2 ⟨hx, hn⟩).2 hU

theorem mem_idealPow_iff_of_one_mem {R : Subalgebra k K} {I : IdealSheaf k K} (hsub : I R ⊆ (R : Set K)) (h1 : (1 : K) ∈ I R) (n : ℕ)
    (f : K) : f ∈ idealPow I n R ↔ f ∈ R := by
  have hspan : Submodule.span R (I R) = 1 := by
    apply le_antisymm
    · rw [Submodule.span_le]
      intro x hx
      exact Submodule.mem_one.2 ⟨⟨x, hsub hx⟩, rfl⟩
    · rw [Submodule.one_eq_span, Submodule.span_le, Set.singleton_subset_iff]
      exact Submodule.subset_span h1
  show f ∈ ((Submodule.span R (I R)) ^ n : Submodule R K) ↔ _
  rw [hspan, one_pow, Submodule.mem_one]
  exact ⟨fun ⟨y, hy⟩ => hy ▸ y.2, fun h => ⟨⟨f, h⟩, rfl⟩⟩
end

section
variable {k K K' : Type u} [CommRing k] [Field K] [Field K'] [Algebra k K] [Algebra K K'] [Algebra k K']
  [IsScalarTower k K K']

theorem isUnitIn_algebraMap_of_comapBase {R' : Subalgebra k K'} {x : K} (h : IsUnitIn (comapBase R') x) : IsUnitIn R' (algebraMap K K' x) :=
  ⟨h.1, (_root_.map_ne_zero _).2 h.2.1, by rw [← map_inv₀]; exact h.2.2⟩

theorem dominates_comapBase {R₁ R' : Subalgebra k K'} (h : Dominates R' R₁) : Dominates (comapBase (K := K) R') (comapBase R₁) :=
  ⟨fun _ hx => h.1 hx, fun _ hx => ⟨h.1 hx.1, fun hU => (h.2 ⟨hx.1, fun hU₁ => hx.2 (isUnitIn_comapBase hU₁)⟩).2 (isUnitIn_algebraMap_of_comapBase hU)⟩⟩

theorem dominates_trans {R₀ R₁ R₂ : Subalgebra k K} (h₁ : Dominates R₂ R₁) (h₀ : Dominates R₁ R₀) : Dominates R₂ R₀ :=
  ⟨h₀.1.trans h₁.1, h₀.2.trans h₁.2⟩
end
end ToricExtensionRegularity

namespace ToricExtensionRegularity
section
variable {k K K' : Type u} [CommRing k] [Field K] [Field K'] [Algebra k K] [Algebra K K'] [Algebra k K']
  [IsScalarTower k K K']

theorem adjoinElement_le {A : Subalgebra k K} {μ : K'} {O : Subalgebra k K'} (hA : A ≤ comapBase O) (hμ : μ ∈ O) :
    adjoinElement A μ ≤ O := by
  unfold adjoinElement
  rw [Algebra.adjoin_le_iff, Set.union_subset_iff, Set.singleton_subset_iff]
  refine ⟨?_, hμ⟩
  rintro _ ⟨a, ha, rfl⟩
  exact hA ha
end
end ToricExtensionRegularity

theorem toricExtensionGoodOfPullUnit_of_varietyProperties (k : Type u) [CommRing k] (hB : ChartAxioms k) (hV : VarietyProperties k) : ToricExtensionGoodOfPullUnit k := by
  intro K _ _ _ j F c₀ _ K' _ _ _ _ μ htr hadj R' hR' h1
  have : FaithfulSMul k K' := faithfulSMul_extensionField (K := K)
  have hμ : μ ∈ R' := generator_mem_of_mem_cube hR'
  obtain ⟨⟨R₁, hR₁, jj, hjJ, hj0, Bn, hBn, hspec, hdom⟩, -⟩ := hR'
  have hloc : IsLocalSubalgebra R' := (hB.spec_iff.1 hspec).1
  obtain ⟨A, hAc, hAX, hR₁A⟩ := hR₁
  have hR₁le : adjoinElement A μ ≤ R₁ := le_of_mem_spec hR₁A
  have hAle₁ : A ≤ comapBase R₁ := fun a ha => hR₁le (mapToExtensionField_le_adjoinElement A μ (algebraMap_mem_mapToExtensionField ha))
  have hAle : A ≤ comapBase R' := fun a ha => hdom.1 (hAle₁ ha)
  obtain ⟨R, ⟨hRA, hRd⟩, -⟩ := hB.centre (isLocalSubalgebra_comapBase hloc) hAle
  have hRX : R ∈ F.X := hAX hRA
  have huniq : ∀ R₀ ∈ F.X, Dominates (comapBase R') R₀ → R₀ = R := fun R₀ h0 hd0 =>
    hV.dom_eq F.var h0 hRX (isLocalSubalgebra_comapBase hloc) hd0 hRd
  obtain ⟨S, -, hSA, -, hπS⟩ := F.idl A hAc hAX
  have hAR : A ≤ R := le_of_mem_spec hRA
  have hπsub : F.π R ⊆ (R : Set K) := by
    rw [hπS R hRA]; exact spanIn_subset_self (fun x hx => hAR (hSA hx))
  have h1R : (1 : K) ∈ F.π R := by
    by_contra hn
    have hgen : (algebraMap K K' '' {f | ∃ R₀ ∈ F.X, Dominates (comapBase R') R₀ ∧ f ∈ F.π R₀}) ⊆ nonUnitsIn R' := by
      rintro _ ⟨f, ⟨R₀, h0, hd0, hf⟩, rfl⟩
      rw [huniq R₀ h0 hd0] at hf
      have hfR : f ∈ R := hπsub hf
      have hnU : ¬ IsUnitIn R f := by
        intro hU
        apply hn
        have : (1 : K) = f⁻¹ * f := (inv_mul_cancel₀ hU.2.1).symm
        rw [this, hπS R hRA]
        have hf' : f ∈ spanIn R S := by rw [← hπS R hRA]; exact hf
        have := Submodule.smul_mem (Submodule.span R S) (⟨f⁻¹, hU.2.2⟩ : R) hf'
        rwa [Subalgebra.smul_def, smul_eq_mul] at this
      obtain ⟨hfd, hfnU⟩ := hRd.2 ⟨hfR, hnU⟩
      exact ⟨hfd, fun hU => hfnU (isUnitIn_comapBase hU)⟩
    have h1' : (1 : K') ∈ nonUnitsIn R' := by
      rw [← hB.nonU_add hloc]
      exact Submodule.span_mono hgen h1
    exact h1'.2 ⟨R'.one_mem, one_ne_zero, by rw [inv_one]; exact R'.one_mem⟩
  obtain ⟨hlocR, -, -, hnoeth, -⟩ := hB.pt ⟨A, hAc, hRA⟩
  have : IsLocalRing R := hB.loc_iff.1 hlocR
  have : IsNoetherianRing R := hnoeth
  have : IsRegularLocalRing R := isRegularLocalRing_of_logCoordinates hB (F.reg R hRX h1R).some h1R
  have hBAc : IsNormalAffineChart (adjoinElement A μ) := isNormalAffineChart_adjoinElement hAc htr hadj
  have hBA : adjoinElement A μ ≤ R' := hR₁le.trans hdom.1
  obtain ⟨Rs, ⟨hRsB, hRsd⟩, huniqB⟩ := hB.centre hloc hBA
  have hR₁eq : R₁ = Rs := huniqB R₁ ⟨hR₁A, hdom⟩
  obtain ⟨-, hRsN, -⟩ := hB.pt ⟨adjoinElement A μ, hBAc, hRsB⟩
  have hloc₁ : IsLocalSubalgebra R₁ := (hB.spec_iff.1 hR₁A).1
  obtain ⟨R₀, ⟨hR₀A, hR₀d⟩, -⟩ := hB.centre (isLocalSubalgebra_comapBase (K := K) hloc₁) hAle₁
  have hR₀R : R₀ = R := huniq R₀ (hAX hR₀A) (dominates_trans (dominates_comapBase hdom) hR₀d)
  rw [hR₀R] at hR₀d
  have hpowR := mem_idealPow_iff_of_one_mem hπsub h1R c₀
  have hpull : pullToExtension F.X (idealPow F.π c₀) R₁ ⊆ (R₁ : Set K') := by
    apply spanIn_subset_self
    rintro _ ⟨f, ⟨R₂, h2, hd2, hf⟩, rfl⟩
    have hR₂ : R₂ = R := huniq R₂ h2 (dominates_trans (dominates_comapBase hdom) hd2)
    rw [hR₂] at hf hd2
    exact hd2.1 ((hpowR f).1 hf)
  have hμ₁ : μ ∈ R₁ := hR₁le (mem_adjoinElement_self A μ)
  have hJsub : cubeIdeal F.X F.π c₀ μ R₁ ⊆ (R₁ : Set K') :=
    spanIn_subset_self (Set.union_subset (Set.singleton_subset_iff.2 hμ₁) hpull)
  have hJ1 : (1 : K') ∈ cubeIdeal F.X F.π c₀ μ R₁ := by
    apply Submodule.subset_span
    right
    apply Submodule.subset_span
    exact ⟨1, ⟨R, hRX, hR₀d, (hpowR 1).2 R.one_mem⟩, map_one _⟩
  have hCle : Algebra.adjoin k ((R₁ : Set K') ∪ (fun f => f / jj) '' cubeIdeal F.X F.π c₀ μ R₁) ≤ Bn := by
    rw [hBn]; exact le_normalization _
  have hBnR' : Bn ≤ R' := le_of_mem_spec hspec
  have hjinv : jj⁻¹ ∈ R' := by
    have : (1 : K') / jj ∈ Bn := hCle (Algebra.subset_adjoin (Or.inr ⟨1, hJ1, rfl⟩))
    rw [one_div] at this; exact hBnR' this
  have hjR₁ : jj ∈ R₁ := hJsub hjJ
  have hjU : IsUnitIn Rs jj := isUnitIn_of_dominates hRsd (hR₁eq ▸ hjR₁) ⟨hdom.1 hjR₁, hj0, hjinv⟩
  have hCs : Algebra.adjoin k ((R₁ : Set K') ∪ (fun f => f / jj) '' cubeIdeal F.X F.π c₀ μ R₁) ≤ Rs := by
    rw [Algebra.adjoin_le_iff, Set.union_subset_iff]
    refine ⟨fun x hx => hR₁eq ▸ hx, ?_⟩
    rintro _ ⟨f, hf, rfl⟩
    show f / jj ∈ Rs
    rw [div_eq_mul_inv]
    exact Rs.mul_mem (hR₁eq ▸ hJsub hf) hjU.2.2
  have hBnRs : Bn ≤ Rs := by
    rw [hBn]
    apply Algebra.adjoin_le
    intro x hx
    apply hRsN
    rw [hB.normal_val]
    intro O hO hle
    exact (hB.normal_val.1 hx) O hO (hCs.trans hle)
  have hR'Rs : R' ≤ Rs := by
    intro x hx
    obtain ⟨a, ha, b, hb, hbU, rfl⟩ := (hB.spec_iff.1 hspec).2.2 x hx
    rw [div_eq_mul_inv]
    exact Rs.mul_mem (hBnRs ha) (isUnitIn_of_dominates hRsd (hBnRs hb) hbU).2.2
  have hR'eq : R' = Rs := le_antisymm hR'Rs hRsd.1
  have hspecA : R' ∈ spec (adjoinElement A μ) := hR'eq ▸ hRsB
  have hRle : adjoinElement R μ ≤ R' := adjoinElement_le hRd.1 hμ
  have hspecR : R' ∈ spec (adjoinElement R μ) := hB.mid hspecA (adjoinElement_le (hAR.trans (fun a ha => mapToExtensionField_le_adjoinElement R μ (algebraMap_mem_mapToExtensionField ha)))
    (mem_adjoinElement_self R μ)) hRle
  have : IsRegularLocalRing R' := isRegularLocalRing_of_adjoinElement_le hB htr hRle hspecR (fun r hr hU => by
    by_contra hn
    exact (hRd.2 ⟨hr, hn⟩).2 (isUnitIn_comapBase hU))
  exact nonempty_logCoordinates_of_isRegularLocalRing hB _ h1

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
