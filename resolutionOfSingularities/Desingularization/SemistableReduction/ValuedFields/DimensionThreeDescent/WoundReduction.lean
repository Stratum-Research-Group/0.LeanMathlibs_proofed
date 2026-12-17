import Desingularization.SemistableReduction.ValuedFields.DimensionThreeDescent.TotalDegreeMap
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.AlmostInvariantElements

variable {p : ℕ} [Fact p.Prime] {KK : Type u} [NormedField KK] [IsUltrametricDist KK]
  [CompleteSpace KK] [CharP KK p]

theorem mem_base (Z : EndomorphismData p KK) (i : Fin Z.e) : Z.s i ∈ Z.Kc := by
  have : (Z.s i) ∈ (Z.Kc : Set Z.K') := by
    rw [Z.Kc_eq]
    exact subset_closure (le_sup_right (a := Z.F.P) (Subfield.subset_closure ⟨i, rfl⟩))
  exact this

theorem isSeparable_of_forall (Z : EndomorphismData p KK) (θ : Z.K') (hsep : IsSeparable Z.Kc θ) :
    ∀ x ∈ Z.Kc ⊔ Subfield.closure {θ}, IsSeparable Z.Kc x := by
  intro x hx
  haveI : Algebra.IsSeparable Z.Kc (IntermediateField.adjoin Z.Kc ({θ} : Set Z.K')) :=
    (IntermediateField.isSeparable_adjoin_simple_iff_isSeparable _ _).2 hsep
  have hle : Z.Kc ⊔ Subfield.closure {θ} ≤
      (IntermediateField.adjoin Z.Kc ({θ} : Set Z.K')).toSubfield := by
    refine sup_le (fun y hy => ?_) (Subfield.closure_le.2 ?_)
    · exact (IntermediateField.adjoin Z.Kc ({θ} : Set Z.K')).algebraMap_mem ⟨y, hy⟩
    · intro y hy
      rw [Set.mem_singleton_iff.1 hy]
      exact IntermediateField.mem_adjoin_simple_self Z.Kc θ
  exact IntermediateField.isSeparable_of_mem_isSeparable Z.Kc Z.K' (hle hx)

theorem preimage_intermediate (hPB : PullbackProperties.{u} p) (Z : EndomorphismData p KK) (θ : Z.K') (K1 : Subfield Z.K')
    (hK1 : K1 = Z.Kc ⊔ Subfield.closure {θ}) (hle : Z.Kc ≤ K1) (hsep : IsSeparable Z.Kc θ) :
    IsOrthogonalBasis p (fun i => (⟨Z.s i, hle (mem_base Z i)⟩ : K1)) := by
  haveI : CompleteSpace Z.K' := Z.cpl.completeSpace_coe
  have hP : IsOrthogonalBasis p (Fin.elim0 : Fin 0 → Z.F.P) := basisFamily_empty fun x => by
    obtain ⟨y, hy, hyx⟩ := Z.F.perf x x.2
    exact ⟨⟨y, hy⟩, Subtype.ext hyx⟩
  have h3 := (hPB.2.2.1 Z.K' Z.F.P Z.Kc 0 Z.e Fin.elim0 Z.s
    (Sum.elim (fun i => i.elim0) (fun i => ⟨Z.s i, mem_base Z i⟩)) hP (basisFamily_sum_left Z.opb _) Z.Kc_eq
    (by intro i; rcases i with i | i; exact i.elim0; rfl)).1
  have hzc := basisFamily_of_sum_left _ h3
  exact hPB.2.1 Z.K' Z.Kc K1 Z.e (fun i => ⟨Z.s i, mem_base Z i⟩) hle hzc Z.opb
    (fun x hx => isSeparable_of_forall Z θ hsep x (hK1 ▸ hx))

def submodule {E : Type u} [NormedField E] {K1 : Subfield E} {m : ℕ} {c : Fin m → E} {M' : Matrix (Fin m) (Fin m) E}
    (hM' : IsFramedIn K1 c M') : Matrix (Fin m) (Fin m) K1 := fun a l => ⟨M' a l, hM'.2.2 a l⟩

def ideal (Z : EndomorphismData p KK) (K1 : Subfield Z.K') : Set (MvPolynomial (Fin Z.F.m) K1) :=
  {G | G.totalDegree ≤ Z.N ∧ MvPolynomial.eval₂ (Z.K'.subtype.comp K1.subtype) Z.h G = 0}

theorem span_ideal_eq (Z : EndomorphismData p KK) (θ : Z.K') (K1 : Subfield Z.K') (hle : Z.Kc ≤ K1)
    (hθ₀ : Z.θ₀ ∈ K1) :
    Submodule.span Z.K' (MvPolynomial.map K1.subtype '' ideal Z K1) = Submodule.span Z.K' Z.F.I := by
  apply le_antisymm
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨G, ⟨hGd, hGe⟩, rfl⟩
    exact (Z.I_eq _).2 ⟨(totalDegree_map_le _ G).trans hGd, by
      rw [MvPolynomial.eval₂_map]; exact hGe⟩
  · refine Submodule.span_le.2 fun G hG => ?_
    obtain ⟨hd, he⟩ := (Z.I_eq G).1 (Submodule.subset_span hG)
    have hB : Z.F.B ≤ K1 := Z.B_le.trans (sup_le hle (Subfield.closure_le.2
      (Set.singleton_subset_iff.2 hθ₀)))
    have hr : G ∈ Set.range (MvPolynomial.map K1.subtype) := by
      rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
      intro c hc
      obtain ⟨n, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.1 hc
      exact ⟨⟨_, hB (Z.F.rat G hG n)⟩, rfl⟩
    obtain ⟨G₁, rfl⟩ := hr
    refine Submodule.subset_span ⟨G₁, ⟨?_, ?_⟩, rfl⟩
    · rwa [totalDegree_map_of_injective _ K1.subtype_injective] at hd
    · rw [MvPolynomial.eval₂_map] at he
      exact he

theorem isWound_reduction_submodule (hTraceOfWound : traceOfWound.{u} p) (hPB : PullbackProperties.{u} p) (Z : EndomorphismData p KK) (hW : IsWound (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree.reduction Z.F.M Z.F.I))
    (θ : Z.K') (K1 : Subfield Z.K') (hK1 : K1 = Z.Kc ⊔ Subfield.closure {θ}) (hθ₀ : Z.θ₀ ∈ K1)
    (hsep : IsSeparable Z.Kc θ) (M' : Matrix (Fin Z.F.m) (Fin Z.F.m) Z.K')
    (hM' : IsFramedIn K1 (fun a => Z.F.M a a) M') (hWi : LiesWithin M' Z.F.M 1) :
    IsWound (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree.reduction (submodule hM') (ideal Z K1)) := by
  have hle : Z.Kc ≤ K1 := hK1 ▸ le_sup_left
  have hopb := preimage_intermediate hPB Z θ K1 hK1 hle hsep
  have h1 := hTraceOfWound.1 K1 Z.K' K1.subtype Z.e 0 Z.F.m _ Fin.elim0 (submodule hM') (ideal Z K1) (fun x => rfl) hopb
    (basisFamily_sum_right Z.opb _) (fun a h => (Z.F.diag a).2 (by
      have := congrArg Subtype.val h; simp only [submodule] at this
      have e := hM'.1 a; simp only at e; rw [← e]; exact this))
    (fun a l h => Subtype.ext (hM'.2.1 a l h)) ⟨Z.N, fun G hG => hG.1⟩
  have hMM : (submodule hM').map K1.subtype = M' := by ext a l; rfl
  rw [h1, hMM, reduction_congr M' (span_ideal_eq Z θ K1 hle hθ₀)]
  have h2 := hTraceOfWound.2 Z.K' Z.F.j Z.F.m Z.F.u (fun a => Z.F.M a a) Z.F.M M' Z.F.I Z.F.opb
    (fun a => (Z.F.diag a).2) ⟨fun a => rfl, Z.F.tri, fun _ _ => trivial⟩
    ⟨hM'.1, hM'.2.1, fun _ _ => trivial⟩ (within_symm hWi) Z.F.deg
  exact h2.1 hW

end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.AlmostInvariantElements
