import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.GradedDoubleChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.AdicFormallyEtaleLifting.PartRegularSystems
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.NonUnitFractions
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltFrame
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltedDoubleChart
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc (PresentationRing monomialX torusWeight IsBoundaryConnected IsSncAtPrime ExistsFrameOfGradedSncDomain GradedChartBoundaryProperties)

universe u

def IsSncAlong {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] {r : ℕ} (AA : Subalgebra Λ K) (X : Fin r → AA) :
    Prop :=
  ∀ (Q : Ideal AA) [Q.IsPrime], IsRegularLocalRing (Localization.AtPrime Q) ∧
    ∀ (s : ℕ) (ι : Fin s → Fin r), Function.Injective ι → (∀ l, X (ι l) ∈ Q) →
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatToricModelOfRegularQuotient.IsPartRegularSystemOfParameters (fun l => algebraMap AA (Localization.AtPrime Q) (X (ι l)))

def SncAlongOfBoundarySnc (Λ : Type u) [CommRing Λ] : Prop :=
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (n r : ℕ) (F : EquivariantBoundaryVariety Λ K n) (AA : Subalgebra Λ K)
    (α : Fin r → ℕ) (X : Fin r → AA), Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart AA → F.X = spec AA → (∀ i, 1 ≤ α i) →
    (∀ R ∈ F.X, IsStrictNormalCrossingsPrincipal (pullback F.X F.π) R) →
    (∀ R ∈ F.X, pullback F.X F.π R = spanIn R {∏ i, ((X i : AA) : K) ^ α i}) →
    (∀ i, (Ideal.span {X i} : Ideal AA).IsPrime) → (∀ i i', Ideal.span {X i} = (Ideal.span {X i'} : Ideal AA) → i = i') →
    IsSncAlong AA X

variable {p : ℕ} [Fact p.Prime]

def ExistsGradedTiltOfChartRing (Λ : Type u) [CommRing Λ] [IsNoetherianRing Λ] [IsLocalRing Λ] {κ : Type u} [Field κ] [CharP κ p]
    {red : Λ →+* κ} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ}
    (_hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ) : Prop :=
  ∀ (K₃ : Type u) [Field K₃] [Algebra Λ K₃] [FaithfulSMul Λ K₃] (n r N c : ℕ) (G : TorusGrading Λ K₃ n)
    (AA : Subalgebra Λ K₃) (α : Fin r → ℕ) (X : Fin r → AA) (w : Fin r ⊕ Fin N → (Fin n → ℤ))
    (ψ : PresentationRing Λ r N →ₐ[Λ] AA) (g₀ : PresentationRing Λ r N) (h : Fin m → PresentationRing Λ r N) (f : Fin c → PresentationRing Λ r N)
    (δ₁ : PresentationRing Λ r N),
    (∀ i, 1 ≤ α i) → Function.Surjective ψ → (∀ i, ψ (MvPolynomial.X (Sum.inl i)) = X i) →
    (∀ v, ((ψ (MvPolynomial.X v) : AA) : K₃) ∈ G.pc (w v)) →
    MvPolynomial.IsWeightedHomogeneous w g₀ (-(∑ i, α i • w (Sum.inl i))) →
    ψ ((p : PresentationRing Λ r N) - monomialX α * g₀) = 0 →
    (∀ l, MvPolynomial.IsWeightedHomogeneous w (h l) (-(∑ i, α i • w (Sum.inl i))) ∧
      ψ (MvPolynomial.C (t l) - monomialX α * h l) = 0) →
    IsFreeConormalPresentation w ψ p α t g₀ h f δ₁ →
    (∀ I : Finset (Fin r), I.Nonempty →
      ∀ P : Ideal (AA ⧸ Ideal.span ((fun i => X i) '' (I : Set (Fin r)))), ∀ _ : P.IsPrime,
        IsRegularLocalRing (Localization.AtPrime P)) →
    IsSncAlong AA X →
    (∀ e : AA, (∃ k : ℕ, (e ^ 2 - e) ^ k ∈ Ideal.span {∏ i, X i ^ α i}) →
        (∃ k : ℕ, e ^ k ∈ Ideal.span {∏ i, X i ^ α i}) ∨ (∃ k : ℕ, (1 - e) ^ k ∈ Ideal.span {∏ i, X i ^ α i})) →
    ¬ IsUnit (∏ i, X i ^ α i) →
    (∀ Q : Ideal AA, Q.IsPrime → ∃ (s t : AA) (e : Fin n → ℤ), s ∉ Q ∧ t ∉ Q ∧
        ((s : AA) : K₃) ∈ G.pc e ∧ ((t : AA) : K₃) ∈ G.pc (e - ∑ i, α i • w (Sum.inl i))) →
    ∃ (D : Type u) (_ : CommRing D) (_ : IsDomain D) (_ : Algebra κ D) (𝒟 : (Fin n → ℤ) → Submodule κ D)
      (_ : GradedAlgebra 𝒟) (x : Fin r → D)
      (eD : AA ⧸ Ideal.span {∏ i, X i ^ α i} ≃+* D ⧸ Ideal.span {∏ i, x i ^ α i}),
      Algebra.FiniteType κ D ∧ (∀ i, x i ∈ 𝒟 (w (Sum.inl i))) ∧ (∏ i, x i ^ α i) ≠ 0 ∧
      ¬ IsUnit (∏ i, x i ^ α i) ∧ (∀ (Q : Ideal D) [Q.IsPrime], IsSncAtPrime Q (∏ i, x i ^ α i)) ∧
      (∀ Q : Ideal D, Q.IsPrime → ∃ (s t : D) (e : Fin n → ℤ), s ∉ Q ∧ t ∉ Q ∧ s ∈ 𝒟 e ∧
        t ∈ 𝒟 (e - ∑ i, α i • w (Sum.inl i))) ∧
      (∀ i, eD (Ideal.Quotient.mk _ (X i)) = Ideal.Quotient.mk _ (x i)) ∧
      (∀ c : Λ, eD (Ideal.Quotient.mk _ (algebraMap Λ AA c)) = Ideal.Quotient.mk _ (algebraMap κ D (red c))) ∧
      (∀ (l : Fin n → ℤ) (a : AA), (a : K₃) ∈ G.pc l → ∃ d ∈ 𝒟 l, eD (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ d) ∧
      (∀ (l : Fin n → ℤ), ∀ d ∈ 𝒟 l, ∃ a : AA, (a : K₃) ∈ G.pc l ∧ eD (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ d)

namespace GradedDecomposition

variable {κ Kb : Type u} [Field κ] [Field Kb] [Algebra κ Kb] {n : ℕ}

theorem isHomogeneous_of_gradedAlgebra {D : Type u} [CommRing D] [Algebra κ D] (𝒟 : (Fin n → ℤ) → Submodule κ D) [GradedAlgebra 𝒟]
    (Gb : TorusGrading κ Kb n) (AAb : Subalgebra κ Kb) (j : D ≃ₐ[κ] AAb)
    (hj : ∀ l, ∀ x ∈ 𝒟 l, ((j x : AAb) : Kb) ∈ Gb.pc l) : Gb.IsHomogeneous AAb := by
  classical
  intro y hy
  have hyj : y = ((j (j.symm ⟨y, hy⟩) : AAb) : Kb) := by simp
  rw [hyj, ← DirectSum.sum_support_decompose 𝒟 (j.symm ⟨y, hy⟩), map_sum, AddSubmonoidClass.coe_finsetSum]
  refine Submodule.sum_mem _ fun l _ => ?_
  exact Submodule.mem_iSup_of_mem l ⟨hj l _ (SetLike.coe_mem _), (j _).2⟩

theorem eq_decompose_symm_of_mem_piece {D : Type u} [CommRing D] [Algebra κ D] (𝒟 : (Fin n → ℤ) → Submodule κ D) [GradedAlgebra 𝒟]
    (Gb : TorusGrading κ Kb n) (AAb : Subalgebra κ Kb) (j : D ≃ₐ[κ] AAb)
    (hj : ∀ l, ∀ x ∈ 𝒟 l, ((j x : AAb) : Kb) ∈ Gb.pc l) (g : Fin n → ℤ) (b : AAb) (hb : (b : Kb) ∈ Gb.pc g) :
    b = j (DirectSum.decompose 𝒟 (j.symm b) g) := by
  classical
  set d := j.symm b with hd
  set T := insert g (DirectSum.decompose 𝒟 d).support with hT
  have hsum : ∑ l ∈ T, ((DirectSum.decompose 𝒟 d l : D)) = d := by
    rw [← Finset.sum_subset (Finset.subset_insert g _) (fun l _ hl => by
      simpa using hl)]
    exact DirectSum.sum_support_decompose 𝒟 d
  have hbj : (b : Kb) = ∑ l ∈ T, ((j (DirectSum.decompose 𝒟 d l) : AAb) : Kb) := by
    have : b = j d := by simp [hd]
    conv_lhs => rw [this, ← hsum]
    rw [map_sum, AddSubmonoidClass.coe_finsetSum]
  rw [← Finset.add_sum_erase T _ (Finset.mem_insert_self g _)] at hbj
  have hrest : ∑ l ∈ T.erase g, ((j (DirectSum.decompose 𝒟 d l) : AAb) : Kb) ∈ ⨆ (l) (_ : l ≠ g), Gb.pc l := by
    refine Submodule.sum_mem _ fun l hl => ?_
    exact Submodule.mem_iSup_of_mem l (Submodule.mem_iSup_of_mem (Finset.ne_of_mem_erase hl)
      (hj l _ (SetLike.coe_mem _)))
  have hgc : ((j (DirectSum.decompose 𝒟 d g) : AAb) : Kb) ∈ Gb.pc g := hj g _ (SetLike.coe_mem _)
  have hz := (Submodule.disjoint_def.1 (Gb.indep g))
    (∑ l ∈ T.erase g, ((j (DirectSum.decompose 𝒟 d l) : AAb) : Kb))
    (by
      have : ∑ l ∈ T.erase g, ((j (DirectSum.decompose 𝒟 d l) : AAb) : Kb) =
          (b : Kb) - ((j (DirectSum.decompose 𝒟 d g) : AAb) : Kb) := by rw [hbj]; ring
      rw [this]; exact Submodule.sub_mem _ hb hgc) hrest
  apply Subtype.ext
  rw [hbj, hz, add_zero]

end GradedDecomposition

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltedDoubleChart.GradedDecomposition in
theorem existsGradedTiltOfChart_of_existsGradedTiltOfChartRing (Λ : Type u) [CommRing Λ] [IsNoetherianRing Λ] [IsLocalRing Λ] {κ : Type u} [Field κ]
    [CharP κ p] {red : Λ →+* κ} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ}
    (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ) (hR : ExistsGradedTiltOfChartRing Λ hB) (hS : SncAlongOfBoundarySnc Λ)
    (hF : ∀ (kb : Type u) [Field kb], ExistsFrameOfGradedSncDomain kb) : ExistsGradedTiltOfChart Λ hB := by
  intro K₃ _ _ _ jj r F₃ AA α X N c w ψ g₀ h f δ₁ hch hX hp hsc1 hinv hsnc hα hπ hXw hprime hdist hψ hψX hw hψw hg₀
    hg₀ψ hh hpres hreg hconn hne
  classical
  set gA : AA := ∏ i, X i ^ α i with hgA
  have hgAK : ((gA : AA) : K₃) = ∏ i, ((X i : AA) : K₃) ^ α i := by simp [hgA]
  have hgd : ((gA : AA) : K₃) ∈ F₃.G.pc (∑ i, α i • w (Sum.inl i)) := by
    rw [hgAK]
    exact Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.HomogeneousGenerators.prod_mem_piece F₃.G _ _ _ fun i _ =>
      Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.HomogeneousGenerators.pow_mem_piece F₃.G (by rw [hw]; exact hXw i) _
  obtain ⟨hc1, hc2, hc3⟩ := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.gradedChartBoundaryProperties Λ K₃ (jj + r) F₃ AA gA _ hch hX hinv hgd
    (fun R hR => by rw [hπ R hR, hgAK])
  have hrsnc : IsSncAlong AA X := hS K₃ (jj + r) r F₃ AA α X hch hX hα hsnc hπ hprime hdist
  obtain ⟨D, _, _, _, 𝒟, _, x, eD, hft, hxw, hg0, hgu, hsncD, hS2D, heX, heR, heF, heB⟩ :=
    hR K₃ (jj + r) r N c F₃.G AA α X w ψ g₀ h f δ₁ hα hψ hψX hψw hg₀ hg₀ψ hh hpres hreg hrsnc
      (hc1 hconn) (hc2 hne) hc3
  have hpk : ((p : ℕ) : κ) = 0 := CharP.cast_eq_zero κ p
  have hgD : (∏ i, x i ^ α i) ∈ 𝒟 (∑ i, α i • w (Sum.inl i)) :=
    SetLike.prod_mem_graded 𝒟 _ _ fun i _ => SetLike.pow_mem_graded _ (hxw i)
  obtain ⟨Kb, _, _, _, Fb, AAb, j, hchb, hXb, hpb, hsncb, hπb, hwb, hneb⟩ :=
    hF κ D (jj + r) 𝒟 (∏ i, x i ^ α i) _ p hft (Fact.out) hpk hgD hg0 hsncD hS2D
  set Xb : Fin r → AAb := fun i => j (x i) with hXbdef
  have hjg : j (∏ i, x i ^ α i) = ∏ i, Xb i ^ α i := by simp [hXbdef, map_prod, map_pow]
  let eJ : D ⧸ Ideal.span {∏ i, x i ^ α i} ≃+* AAb ⧸ Ideal.span {∏ i, Xb i ^ α i} :=
    Ideal.quotientEquiv _ _ j.toRingEquiv (by
      rw [Ideal.map_span, Set.image_singleton]
      congr 1
      rw [← hjg]; rfl)
  have heJ : ∀ y : D, eJ (Ideal.Quotient.mk _ y) = Ideal.Quotient.mk _ (j y) := fun y => by
    simp [eJ, Ideal.quotientEquiv_mk]
  refine ⟨Kb, inferInstance, inferInstance, inferInstance, Fb, AAb, Xb, eD.trans eJ, hchb, hXb, hpb,
    isHomogeneous_of_gradedAlgebra 𝒟 Fb.G AAb j hwb, hsncb, ?_, ?_, hneb hgu, ?_, ?_, ?_, ?_⟩
  · intro R hR
    rw [hπb R hR, hjg]
    simp
  · intro i
    have := hwb _ _ (hxw i)
    rwa [hw] at this
  · intro i
    rw [RingEquiv.trans_apply, heX, heJ]
  · intro c'
    rw [RingEquiv.trans_apply, heR, heJ, AlgEquiv.commutes]
  · intro g a ha
    obtain ⟨d, hd, hde⟩ := heF g a ha
    exact ⟨j d, hwb g d hd, by rw [RingEquiv.trans_apply, hde, heJ]⟩
  · intro g b hb
    have hbe := eq_decompose_symm_of_mem_piece 𝒟 Fb.G AAb j hwb g b hb
    obtain ⟨a, ha, hae⟩ := heB g _ (SetLike.coe_mem (DirectSum.decompose 𝒟 (j.symm b) g))
    refine ⟨a, ha, ?_⟩
    rw [RingEquiv.trans_apply, hae, heJ, ← hbe]

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltedDoubleChart
