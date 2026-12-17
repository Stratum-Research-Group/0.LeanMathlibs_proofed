import Desingularization.SemistableReduction.InitialFrames.EssFiniteTypeGenerators
universe u

namespace Desingularization.SemistableReduction.AffinoidFrames.SeparableRelations
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  [IsUltrametricDist P] {p : ℕ} {η : K →ₐ[k] P} {n n' j m : ℕ}

theorem exists_isSeparableRelationGenerators [Fact p.Prime] [CharP k p] (T : HullSetting p η n n' j m) (hfin : Algebra.EssFiniteType k K)
    (hadd : ∀ x y, T.restriction (x + y) = T.restriction x + T.restriction y ∧ T.restriction (x * y) = T.restriction x * T.restriction y)
    (hC : ∀ x : T.KK, x.1 ∈ T.K' → T.restriction x = MvPowerSeries.C x.1) :
    ∃ (r : ℕ) (b : Fin r → T.K'), IsSeparableRelationGenerators T.toTangentSetting b := by
  classical
  have : IsAlgClosed P := T.big.ac
  have : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  obtain ⟨y₀, -, hy₀sep⟩ := T.ysep
  let B : Subfield P := (T.B₀.map η).toSubfield
  have hBmem : ∀ h ∈ T.B₀, η h ∈ B := fun h hh => ⟨h, hh, rfl⟩
  have hBset : (B : Set P) = η '' T.B₀ := by
    ext x
    constructor
    · rintro ⟨h, hh, rfl⟩
      exact ⟨h, hh, rfl⟩
    · rintro ⟨h, hh, rfl⟩
      exact hBmem h hh
  have hBK : B ≤ T.K' := by
    rintro _ ⟨h, hh, rfl⟩
    exact T.B₀_le h hh
  let L : Subfield P := η.fieldRange.toSubfield
  let y : Fin m → P := fun l => η (y₀ l)
  obtain ⟨s, hs⟩ := exists_finset_adjoin_eq_top_of_essFiniteType hfin
  let S : Finset P := s.image η
  let F₀ : IntermediateField T.B₀ K := IntermediateField.adjoin T.B₀ (Set.range y₀)
  have hF₀ : ∀ z ∈ F₀, η z ∈ Subfield.closure ((B : Set P) ∪ Set.range y) := by
    intro z hz
    induction hz using IntermediateField.adjoin_induction with
    | mem x hx =>
      obtain ⟨l, rfl⟩ := hx
      exact Subfield.subset_closure (Or.inr ⟨l, rfl⟩)
    | algebraMap x => exact Subfield.subset_closure (Or.inl (hBmem _ x.2))
    | add x y _ _ h1 h2 =>
      rw [map_add]
      exact Subfield.add_mem _ h1 h2
    | mul x y _ _ h1 h2 =>
      rw [map_mul]
      exact Subfield.mul_mem _ h1 h2
    | inv x _ h1 =>
      rw [map_inv₀]
      exact Subfield.inv_mem _ h1
  have hsep : ∀ x ∈ L, ∃ f : Polynomial P, f.Separable ∧
      (∀ i, f.coeff i ∈ Subfield.closure ((B : Set P) ∪ Set.range y)) ∧ f.eval x = 0 := by
    rintro _ ⟨g, rfl⟩
    let φ : F₀ →+* P := (η : K →+* P).comp (algebraMap F₀ K)
    refine ⟨(minpoly F₀ g).map φ, (Polynomial.separable_map φ).2 (hy₀sep g), fun i => ?_, ?_⟩
    · rw [Polynomial.coeff_map]
      exact hF₀ _ (SetLike.coe_mem _)
    · rw [Polynomial.eval_map]
      have h1 := Polynomial.hom_eval₂ (minpoly F₀ g) (algebraMap F₀ K) (η : K →+* P) g
      have h2 : Polynomial.eval₂ (algebraMap F₀ K) g (minpoly F₀ g) = 0 := minpoly.aeval F₀ g
      rw [h2, map_zero] at h1
      exact h1.symm
  have hS : ∀ x ∈ L, x ∈ Subfield.closure ((B : Set P) ∪ Set.range y ∪ (S : Set P)) := by
    rintro _ ⟨g, rfl⟩
    have hg := hs g
    induction hg using IntermediateField.adjoin_induction with
    | mem x hx => exact Subfield.subset_closure (Or.inr (Finset.mem_image.2 ⟨x, hx, rfl⟩))
    | algebraMap c =>
      exact Subfield.subset_closure (Or.inl (Or.inl (hBmem _ (T.B₀.algebraMap_mem c))))
    | add x y _ _ h1 h2 =>
      rw [map_add]
      exact Subfield.add_mem _ h1 h2
    | mul x y _ _ h1 h2 =>
      rw [map_mul]
      exact Subfield.mul_mem _ h1 h2
    | inv x _ h1 =>
      rw [map_inv₀]
      exact Subfield.inv_mem _ h1
  have hSL : ∀ x ∈ S, x ∈ L := by
    intro x hx
    obtain ⟨g, -, rfl⟩ := Finset.mem_image.1 hx
    exact ⟨g, rfl⟩
  have hyL : ∀ l, y l ∈ L := fun l => ⟨y₀ l, rfl⟩
  obtain ⟨z, hz, hzL⟩ := exists_algebraicIndependent_mem_sup_fieldRange T hadd hC
  have hyK : AlgebraicIndependent T.K' y := algebraicIndependent_of_algebraic_over_closure hBK y z hz hzL (fun x hx => by
    obtain ⟨f, hfs, hfc, hfx⟩ := hsep x hx
    exact ⟨f, hfs.ne_zero, hfc, hfx⟩)
  obtain ⟨r, b, hbK, hbsep, hrel⟩ := exists_separable_generators_of_linear_relations p B T.K' L hBK y hyL hyK S hSL hS hsep
  refine ⟨r, fun s => ⟨b s, hbK s⟩, ⟨fun s => ?_, fun r' g c hc h0 => ?_⟩⟩
  · obtain ⟨fP, hfm, hfs, hfc, hfx⟩ := exists_monic_separable_eval_eq_zero_of_isSeparable (hbsep s)
    let φ₀ : T.B₀ →+* P := (η : K →+* P).comp (algebraMap T.B₀ K)
    have hl : fP ∈ Polynomial.lifts φ₀ := by
      refine (Polynomial.lifts_iff_coeff_lifts fP).2 fun i => ?_
      have := hfc i
      rw [range_algebraMap_subfield] at this
      obtain ⟨h, hh, hhe⟩ := this
      exact ⟨⟨h, hh⟩, hhe⟩
    obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_degree_eq_and_monic hl hfm
    refine ⟨q.map (algebraMap T.B₀ K), hqm.map _, fun i => ?_, ?_, ?_⟩
    · rw [Polynomial.coeff_map]
      exact SetLike.coe_mem _
    · have : q.Separable := (Polynomial.separable_map φ₀).1 (hq ▸ hfs)
      exact (Polynomial.separable_map _).2 this
    · rw [Polynomial.eval₂_map]
      show Polynomial.eval₂ φ₀ (b s) q = 0
      rw [Polynomial.eval₂_eq_eval_map, hq, hfx]
  · obtain ⟨e, a, d, haK, hdB, hd0, hca⟩ :=
      hrel r' (fun s => η (g s)) (fun s => ⟨g s, rfl⟩) c hc h0
    refine ⟨e, a, d, haK, fun l s => ?_, hd0, hca⟩
    have := hdB l s
    rw [hBset] at this
    exact this

end
end Desingularization.SemistableReduction.AffinoidFrames.SeparableRelations
