import Desingularization.SemistableReduction.ValuedFields.DimensionThreeDescent.CompletionGenerator
import Desingularization.SemistableReduction.ValuedFields.DimensionThreeDescent.AdmissibleGroup
open Polynomial Filter Topology
open Desingularization.SemistableReduction.RegularModels.HullDynamics.TensorValuation Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.AlmostInvariantElements

variable {p : ℕ} [Fact p.Prime] {KK : Type u} [NormedField KK] [IsUltrametricDist KK]
  [CompleteSpace KK] [CharP KK p]

abbrev polynomialGenerator (Z : EndomorphismData p KK) : Subfield Z.fieldExtension := (CompletionRamification.polynomialMap Z).comap Z.fieldExtension.subtype

def scalarGenerator (Z : EndomorphismData p KK) (i : Fin Z.e) : Z.fieldExtension := ⟨Z.s i, Z.s_mem i⟩

abbrev constantGenerator (Z : EndomorphismData p KK) : Subfield Z.fieldExtension :=
  Subfield.closure (((polynomialGenerator Z : Subfield Z.fieldExtension) : Set Z.fieldExtension) ∪ Set.range (scalarGenerator Z))

theorem gaussNorm_C_le (Z : EndomorphismData p KK) : constantGenerator Z ≤ (CompletionRamification.completionIntegers Z).comap Z.fieldExtension.subtype := by
  refine Subfield.closure_le.2 fun t ht => ?_
  rw [CompletionRamification.closedSubspace_eq] at *
  rcases ht with ht | ⟨i, rfl⟩
  · exact Subfield.subset_closure (Or.inl ht)
  · exact Subfield.subset_closure (Or.inr ⟨i, rfl⟩)

theorem gaussNorm_mem_C (Z : EndomorphismData p KK) (y : Z.fieldExtension) (hy : (y : KK) ∈ CompletionRamification.completionIntegers Z) : y ∈ constantGenerator Z := by
  have hle : CompletionRamification.completionIntegers Z ≤ (constantGenerator Z).map Z.fieldExtension.subtype := by
    rw [CompletionRamification.closedSubspace_eq]
    refine Subfield.closure_le.2 fun t ht => ?_
    rcases ht with ht | ⟨i, rfl⟩
    · have htF : t ∈ Z.fieldExtension := le_sup_left (a := CompletionRamification.polynomialMap Z) ht
      exact Subfield.mem_map.2 ⟨⟨t, htF⟩, Subfield.subset_closure (Or.inl ht), rfl⟩
    · exact Subfield.mem_map.2 ⟨scalarGenerator Z i, Subfield.subset_closure (Or.inr ⟨i, rfl⟩), rfl⟩
  obtain ⟨y', hy', he⟩ := Subfield.mem_map.1 (hle hy)
  have : y' = y := Subtype.ext he
  exact this ▸ hy'

theorem gaussNorm_le (Z : EndomorphismData p KK) (i : Fin Z.e) : ‖scalarGenerator Z i‖ ≤ 1 := by
  have h := (Z.opb.2 (fun _ => 0) (fun _ => ⟨0, (Fact.out : p.Prime).pos⟩)).2 i
  exact h

def functionGenerator (Z : EndomorphismData p KK) : Z.F.P →+* Z.fieldExtension where
  toFun a := ⟨((a : Z.K') : KK), le_sup_left (a := CompletionRamification.polynomialMap Z) (Subfield.mem_map.2 ⟨a, a.2, rfl⟩)⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem gaussNorm_eq (hPB : PullbackProperties.{u} p) (Z : EndomorphismData p KK) (G : MvPolynomial (Fin Z.e) Z.fieldExtension)
    (hG : ∀ I, G.coeff I ∈ polynomialGenerator Z) (I : Fin Z.e →₀ ℕ) :
    ‖G.coeff I‖ ≤ ‖MvPolynomial.eval (scalarGenerator Z) G‖ := by
  have : CompleteSpace Z.K' := Z.cpl.completeSpace_coe
  have hr : G ∈ Set.range (MvPolynomial.map (functionGenerator Z)) := by
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro c hc
    obtain ⟨n, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.1 hc
    obtain ⟨a, ha, he⟩ := Subfield.mem_map.1 (hG n)
    exact ⟨⟨a, ha⟩, Subtype.ext he⟩
  obtain ⟨G0, rfl⟩ := hr
  have hP0 : IsOrthogonalBasis p (Fin.elim0 : Fin 0 → Z.F.P) := basisFamily_empty fun x => by
    obtain ⟨y, hy, hyx⟩ := Z.F.perf x x.2
    exact ⟨⟨y, hy⟩, Subtype.ext hyx⟩
  have h3 := (hPB.2.2.1 Z.K' Z.F.P Z.Kc 0 Z.e Fin.elim0 Z.s
    (Sum.elim (fun i => i.elim0) (fun i => ⟨Z.s i, mem_base Z i⟩)) hP0 (basisFamily_sum_left Z.opb _) Z.Kc_eq
    (by intro i; rcases i with i | i; exact i.elim0; rfl)).2
  have h := h3 (MvPolynomial.map Z.F.P.subtype G0) (fun J => by
    rw [MvPolynomial.coeff_map]; exact (G0.coeff J).2) I
  rw [MvPolynomial.coeff_map] at h ⊢
  have he : ((MvPolynomial.eval (scalarGenerator Z) (MvPolynomial.map (functionGenerator Z) G0) : Z.fieldExtension) : KK) =
      ((MvPolynomial.eval Z.s (MvPolynomial.map Z.F.P.subtype G0) : Z.K') : KK) := by
    rw [MvPolynomial.eval_map, MvPolynomial.eval_map]
    change Z.fieldExtension.subtype (MvPolynomial.eval₂ _ _ G0) = Z.K'.subtype (MvPolynomial.eval₂ _ _ G0)
    rw [MvPolynomial.eval₂_comp_left, MvPolynomial.eval₂_comp_left]
    rfl
  change ‖((functionGenerator Z (G0.coeff I) : Z.fieldExtension) : KK)‖ ≤
    ‖((MvPolynomial.eval (scalarGenerator Z) (MvPolynomial.map (functionGenerator Z) G0) : Z.fieldExtension) : KK)‖
  rw [he]
  exact h

theorem good_of_gamma (hPB : PullbackProperties.{u} p) (Z : EndomorphismData p KK) (θ : Z.K') (g : Polynomial Z.Kc)
    (hm : g.Monic) (hg1 : ∀ i, ‖g.coeff i‖ ≤ 1) (hg0 : aeval θ g = 0)
    (hgd : ‖aeval θ (derivative g)‖ = 1) (γ : Z.fieldExtension ≃+* Z.fieldExtension)
    (hiso : ∀ y, ‖(γ y : KK)‖ = ‖(y : KK)‖) (hs : ∀ (y : Z.fieldExtension) i, (y : KK) = Z.s i → γ y = y)
    (hP : ∀ y : Z.fieldExtension, (y : KK) ∈ Z.F.P.map Z.K'.subtype → ((γ y : Z.fieldExtension) : KK) ∈ Z.F.P.map Z.K'.subtype ∧
      (y ≠ 0 → ‖((γ y - y : Z.fieldExtension) : KK)‖ < ‖(y : KK)‖))
    (hP' : ∀ y : Z.fieldExtension, (y : KK) ∈ Z.F.P.map Z.K'.subtype →
      ((γ.symm y : Z.fieldExtension) : KK) ∈ Z.F.P.map Z.K'.subtype ∧
      (y ≠ 0 → ‖((γ.symm y - y : Z.fieldExtension) : KK)‖ < ‖(y : KK)‖)) :
    AdmissibleGroup (CompletionRamification.mkScalar Z θ g hm hg1 hg0 hgd) γ := by
  have hs1 : ∀ i, γ (scalarGenerator Z i) = scalarGenerator Z i := fun i => hs _ i rfl
  have hs2 : ∀ i, γ.symm (scalarGenerator Z i) = scalarGenerator Z i := fun i => by
    rw [RingEquiv.symm_apply_eq]; exact (hs1 i).symm
  refine ⟨hiso, fun y hy => ?_, fun y hy => ?_, fun y hy h1 => ?_⟩
  · exact gaussNorm_C_le Z (map_closure_le (γ := γ) (scalarGenerator Z) hs1 (polynomialGenerator Z) (fun c hc => (hP c hc).1) y
      (gaussNorm_mem_C Z y hy))
  · exact gaussNorm_C_le Z (map_closure_le (γ := γ.symm) (scalarGenerator Z) hs2 (polynomialGenerator Z) (fun c hc => (hP' c hc).1) y
      (gaussNorm_mem_C Z y hy))
  · have hA := almostInvariant_closure (γ := γ) hiso (scalarGenerator Z) hs1 (gaussNorm_le Z) (polynomialGenerator Z)
      (fun c hc => by
        by_cases h0 : c = 0
        · exact Or.inl h0
        · exact Or.inr ((hP c hc).2 h0))
      (gaussNorm_eq hPB Z) y (gaussNorm_mem_C Z y hy)
    rcases hA with rfl | hA
    · have h0 : γ (0 : Z.fieldExtension) = 0 := map_zero γ
      change ‖((γ (0 : Z.fieldExtension) : Z.fieldExtension) : KK) - ((0 : Z.fieldExtension) : KK)‖ < 1
      rw [h0]; simp
    · exact lt_of_lt_of_le hA h1

end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.AlmostInvariantElements
