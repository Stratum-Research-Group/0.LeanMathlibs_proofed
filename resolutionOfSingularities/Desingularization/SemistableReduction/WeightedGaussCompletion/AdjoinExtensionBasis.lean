import Desingularization.SemistableReduction.WeightedGaussCompletion.SimpleRootSetupOfEmbedding
import Desingularization.SemistableReduction.WeightedGaussCompletion.ResiduallyTrivialIsometry
open Polynomial Filter Topology
open Desingularization.SemistableReduction.UniversalPolydiscs.ProjectiveTensorNorm Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.UnipotentFrames

universe u
namespace Desingularization.SemistableReduction.AdditivePolynomials.NearlyInvariantElements

variable {p : ℕ} [Fact p.Prime] {KK : Type u} [NormedField KK] [IsUltrametricDist KK]
  [CompleteSpace KK] [CharP KK p]

abbrev perfectSubfieldInCompositum (Z : ReductionSetup p KK) : Subfield Z.compositum := (ResidueFieldFrameSetup.mapPerfectSubfield Z).comap Z.compositum.subtype

def extensionBasisInCompositum (Z : ReductionSetup p KK) (i : Fin Z.e) : Z.compositum := ⟨Z.s i, Z.s_mem i⟩

abbrev adjoinExtensionBasis (Z : ReductionSetup p KK) : Subfield Z.compositum :=
  Subfield.closure (((perfectSubfieldInCompositum Z : Subfield Z.compositum) : Set Z.compositum) ∪ Set.range (extensionBasisInCompositum Z))

theorem adjoinExtensionBasis_le_comap (Z : ReductionSetup p KK) : adjoinExtensionBasis Z ≤ (ResidueFieldFrameSetup.perfectAdjoinExtensionBasis Z).comap Z.compositum.subtype := by
  refine Subfield.closure_le.2 fun t ht => ?_
  rw [ResidueFieldFrameSetup.perfectAdjoinExtensionBasis_eq_closure] at *
  rcases ht with ht | ⟨i, rfl⟩
  · exact Subfield.subset_closure (Or.inl ht)
  · exact Subfield.subset_closure (Or.inr ⟨i, rfl⟩)

theorem mem_adjoinExtensionBasis_of_coe_mem (Z : ReductionSetup p KK) (y : Z.compositum) (hy : (y : KK) ∈ ResidueFieldFrameSetup.perfectAdjoinExtensionBasis Z) : y ∈ adjoinExtensionBasis Z := by
  have hle : ResidueFieldFrameSetup.perfectAdjoinExtensionBasis Z ≤ (adjoinExtensionBasis Z).map Z.compositum.subtype := by
    rw [ResidueFieldFrameSetup.perfectAdjoinExtensionBasis_eq_closure]
    refine Subfield.closure_le.2 fun t ht => ?_
    rcases ht with ht | ⟨i, rfl⟩
    · have htF : t ∈ Z.compositum := le_sup_left (a := ResidueFieldFrameSetup.mapPerfectSubfield Z) ht
      exact Subfield.mem_map.2 ⟨⟨t, htF⟩, Subfield.subset_closure (Or.inl ht), rfl⟩
    · exact Subfield.mem_map.2 ⟨extensionBasisInCompositum Z i, Subfield.subset_closure (Or.inr ⟨i, rfl⟩), rfl⟩
  obtain ⟨y', hy', he⟩ := Subfield.mem_map.1 (hle hy)
  have : y' = y := Subtype.ext he
  exact this ▸ hy'

theorem norm_extensionBasisInCompositum_le_one (Z : ReductionSetup p KK) (i : Fin Z.e) : ‖extensionBasisInCompositum Z i‖ ≤ 1 := by
  have h := (Z.opb.2 (fun _ => 0) (fun _ => ⟨0, (Fact.out : p.Prime).pos⟩)).2 i
  exact h

def perfectSubfieldToCompositum (Z : ReductionSetup p KK) : Z.F.P →+* Z.compositum where
  toFun a := ⟨((a : Z.K') : KK), le_sup_left (a := ResidueFieldFrameSetup.mapPerfectSubfield Z) (Subfield.mem_map.2 ⟨a, a.2, rfl⟩)⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem norm_coeff_le_norm_eval_extensionBasis (hPB : OrthonormalPBasisTransfer.{u} p) (Z : ReductionSetup p KK) (G : MvPolynomial (Fin Z.e) Z.compositum)
    (hG : ∀ I, G.coeff I ∈ perfectSubfieldInCompositum Z) (I : Fin Z.e →₀ ℕ) :
    ‖G.coeff I‖ ≤ ‖MvPolynomial.eval (extensionBasisInCompositum Z) G‖ := by
  have : CompleteSpace Z.K' := Z.cpl.completeSpace_coe
  have hr : G ∈ Set.range (MvPolynomial.map (perfectSubfieldToCompositum Z)) := by
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro c hc
    obtain ⟨n, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.1 hc
    obtain ⟨a, ha, he⟩ := Subfield.mem_map.1 (hG n)
    exact ⟨⟨a, ha⟩, Subtype.ext he⟩
  obtain ⟨G0, rfl⟩ := hr
  have hP0 : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p (Fin.elim0 : Fin 0 → Z.F.P) := isOrthonormalPBasis_empty fun x => by
    obtain ⟨y, hy, hyx⟩ := Z.F.perf x x.2
    exact ⟨⟨y, hy⟩, Subtype.ext hyx⟩
  have h3 := (hPB.2.2.1 Z.K' Z.F.P Z.Kc 0 Z.e Fin.elim0 Z.s
    (Sum.elim (fun i => i.elim0) (fun i => ⟨Z.s i, extensionBasis_mem_closedSubfield Z i⟩)) hP0 (isOrthonormalPBasis_sumElim_left Z.opb _) Z.Kc_eq
    (by intro i; rcases i with i | i; exact i.elim0; rfl)).2
  have h := h3 (MvPolynomial.map Z.F.P.subtype G0) (fun J => by
    rw [MvPolynomial.coeff_map]; exact (G0.coeff J).2) I
  rw [MvPolynomial.coeff_map] at h ⊢
  have he : ((MvPolynomial.eval (extensionBasisInCompositum Z) (MvPolynomial.map (perfectSubfieldToCompositum Z) G0) : Z.compositum) : KK) =
      ((MvPolynomial.eval Z.s (MvPolynomial.map Z.F.P.subtype G0) : Z.K') : KK) := by
    rw [MvPolynomial.eval_map, MvPolynomial.eval_map]
    change Z.compositum.subtype (MvPolynomial.eval₂ _ _ G0) = Z.K'.subtype (MvPolynomial.eval₂ _ _ G0)
    rw [MvPolynomial.eval₂_comp_left, MvPolynomial.eval₂_comp_left]
    rfl
  change ‖((perfectSubfieldToCompositum Z (G0.coeff I) : Z.compositum) : KK)‖ ≤ ‖((MvPolynomial.eval (extensionBasisInCompositum Z) (MvPolynomial.map (perfectSubfieldToCompositum Z) G0) : Z.compositum) : KK)‖
  rw [he]
  exact h

theorem isResiduallyTrivialIsometry_simpleRootSetup (hPB : OrthonormalPBasisTransfer.{u} p) (Z : ReductionSetup p KK) (θ : Z.K') (g : Polynomial Z.Kc)
    (hm : g.Monic) (hg1 : ∀ i, ‖g.coeff i‖ ≤ 1) (hg0 : aeval θ g = 0)
    (hgd : ‖aeval θ (derivative g)‖ = 1) (γ : Z.compositum ≃+* Z.compositum)
    (hiso : ∀ y, ‖(γ y : KK)‖ = ‖(y : KK)‖) (hs : ∀ (y : Z.compositum) i, (y : KK) = Z.s i → γ y = y)
    (hP : ∀ y : Z.compositum, (y : KK) ∈ Z.F.P.map Z.K'.subtype → ((γ y : Z.compositum) : KK) ∈ Z.F.P.map Z.K'.subtype ∧
      (y ≠ 0 → ‖((γ y - y : Z.compositum) : KK)‖ < ‖(y : KK)‖))
    (hP' : ∀ y : Z.compositum, (y : KK) ∈ Z.F.P.map Z.K'.subtype →
      ((γ.symm y : Z.compositum) : KK) ∈ Z.F.P.map Z.K'.subtype ∧
      (y ≠ 0 → ‖((γ.symm y - y : Z.compositum) : KK)‖ < ‖(y : KK)‖)) :
    IsResiduallyTrivialIsometry (ResidueFieldFrameSetup.simpleRootSetup Z θ g hm hg1 hg0 hgd) γ := by
  have hs1 : ∀ i, γ (extensionBasisInCompositum Z i) = extensionBasisInCompositum Z i := fun i => hs _ i rfl
  have hs2 : ∀ i, γ.symm (extensionBasisInCompositum Z i) = extensionBasisInCompositum Z i := fun i => by
    rw [RingEquiv.symm_apply_eq]; exact (hs1 i).symm
  refine ⟨hiso, fun y hy => ?_, fun y hy => ?_, fun y hy h1 => ?_⟩
  · exact adjoinExtensionBasis_le_comap Z (map_mem_closure_union_range (γ := γ) (extensionBasisInCompositum Z) hs1 (perfectSubfieldInCompositum Z) (fun c hc => (hP c hc).1) y
      (mem_adjoinExtensionBasis_of_coe_mem Z y hy))
  · exact adjoinExtensionBasis_le_comap Z (map_mem_closure_union_range (γ := γ.symm) (extensionBasisInCompositum Z) hs2 (perfectSubfieldInCompositum Z) (fun c hc => (hP' c hc).1) y
      (mem_adjoinExtensionBasis_of_coe_mem Z y hy))
  · have hA := isNearlyInvariant_of_mem_closure (γ := γ) hiso (extensionBasisInCompositum Z) hs1 (norm_extensionBasisInCompositum_le_one Z) (perfectSubfieldInCompositum Z)
      (fun c hc => by
        by_cases h0 : c = 0
        · exact Or.inl h0
        · exact Or.inr ((hP c hc).2 h0))
      (norm_coeff_le_norm_eval_extensionBasis hPB Z) y (mem_adjoinExtensionBasis_of_coe_mem Z y hy)
    rcases hA with rfl | hA
    · have h0 : γ (0 : Z.compositum) = 0 := map_zero γ
      change ‖((γ (0 : Z.compositum) : Z.compositum) : KK) - ((0 : Z.compositum) : KK)‖ < 1
      rw [h0]; simp
    · exact lt_of_lt_of_le hA h1

end Desingularization.SemistableReduction.AdditivePolynomials.NearlyInvariantElements
