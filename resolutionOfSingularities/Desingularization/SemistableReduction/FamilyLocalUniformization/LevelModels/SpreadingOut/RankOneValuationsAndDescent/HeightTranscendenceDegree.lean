import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.LocalizationSubalgebra
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EventuallyDvdUniformizerOfVertexValuations

section
variable {kk : Type u} [Field kk]

theorem exists_algebraicIndependent_of_isIntegral {C Bo E : Type u} [CommRing C] [CommRing Bo] [Field E] [Algebra kk C] [Algebra kk Bo] [Algebra kk E]
    [Algebra C Bo] [IsScalarTower kk C Bo] [Algebra.IsIntegral C Bo] (ρ : Bo →ₐ[kk] E) (hsurj : ∀ x : E, ∃ a b, x = ρ a / ρ b)
    {d : ℕ} (hd : Algebra.trdeg kk E = d) :
    ∃ W : Fin d → C, AlgebraicIndependent kk (fun i => ρ (algebraMap C Bo (W i))) := by
  classical
  let φ : C →ₐ[kk] E := ρ.comp (IsScalarTower.toAlgHom kk C Bo)
  set s : Set E := Set.range φ with hs
  set S := Algebra.adjoin kk s with hS
  let f : C →+* S :=
    { toFun := fun c => ⟨φ c, Algebra.subset_adjoin ⟨c, rfl⟩⟩
      map_one' := Subtype.ext (map_one φ)
      map_mul' := fun a b => Subtype.ext (map_mul φ a b)
      map_zero' := Subtype.ext (map_zero φ)
      map_add' := fun a b => Subtype.ext (map_add φ a b) }
  have hb : ∀ b : Bo, IsAlgebraic S (ρ b) := fun b =>
    ((Algebra.IsIntegral.isIntegral (R := C) b).map_of_comp_eq f ρ.toRingHom (by ext; rfl)).isAlgebraic
  haveI : Algebra.IsAlgebraic S E := ⟨fun x => by
    obtain ⟨a, b, rfl⟩ := hsurj x
    rw [div_eq_mul_inv]
    exact (hb a).mul (IsAlgebraic.inv_iff.2 (hb b))⟩
  obtain ⟨t, hts, ht⟩ := exists_isTranscendenceBasis_subset (R := kk) s
  have hc : Cardinal.mk t = d := by rw [ht.cardinalMk_eq_trdeg, hd]
  obtain ⟨e⟩ := Cardinal.mk_eq_nat_iff.1 hc
  choose W hW using fun i : Fin d => hts (e.symm i).2
  refine ⟨W, ?_⟩
  have := (algebraicIndependent_equiv e.symm (f := ((↑) : t → E))).2 ht.1
  convert this using 1
  ext i
  exact hW i

end

variable {kk F : Type u} [Field kk] [Field F] [Algebra kk F]

theorem exists_height_add_trdeg_eq [Desingularization.PerfectBaseField kk] {Bo : Subalgebra kk F} (hfg : Bo.FG) (hfr : ∀ x : F, ∃ a ∈ Bo, ∃ b ∈ Bo, b ≠ 0 ∧ x = a / b)
    {N : ℕ} (hN : Algebra.trdeg kk F = N) (q : Ideal Bo) (hq : q.IsPrime) :
    ∃ h d : ℕ, q.height = h ∧ Algebra.trdeg kk (FractionRing (Bo ⧸ q)) = d ∧ h + d = N := by
  haveI : Algebra.FiniteType kk Bo := Bo.fg_iff_finiteType.1 hfg
  haveI : IsFractionRing Bo F := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EventuallyDvdUniformizerOfVertexValuations.isFractionRing_of_forall_eq_div hfr
  have e : FractionRing Bo ≃ₐ[kk] F := (FractionRing.algEquiv Bo F).restrictScalars kk
  exact Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.dimensionFormula kk Bo N (by rw [e.trdeg_eq, hN]) q hq

noncomputable def toResidueField {Bo : Subalgebra kk F} (q : Ideal Bo) : Bo →ₐ[kk] FractionRing (Bo ⧸ q) :=
  (IsScalarTower.toAlgHom kk (Bo ⧸ q) (FractionRing (Bo ⧸ q))).comp (Ideal.Quotient.mkₐ kk q)

theorem toResidueField_eq_zero_iff {Bo : Subalgebra kk F} (q : Ideal Bo) [q.IsPrime] (b : Bo) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EventuallyDvdUniformizerOfVertexValuations.toResidueField q b = 0 ↔ b ∈ q := by
  show algebraMap (Bo ⧸ q) (FractionRing (Bo ⧸ q)) (Ideal.Quotient.mk q b) = 0 ↔ _
  rw [map_eq_zero_iff _ (IsFractionRing.injective (Bo ⧸ q) (FractionRing (Bo ⧸ q))), Ideal.Quotient.eq_zero_iff_mem]

set_option synthInstance.maxHeartbeats 400000 in
theorem exists_eq_toResidueField_div {Bo : Subalgebra kk F} (q : Ideal Bo) [q.IsPrime] (x : FractionRing (Bo ⧸ q)) :
    ∃ a b, x = Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EventuallyDvdUniformizerOfVertexValuations.toResidueField q a / Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EventuallyDvdUniformizerOfVertexValuations.toResidueField q b := by
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := Bo ⧸ q) x
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
  exact ⟨a, b, rfl⟩

set_option synthInstance.maxHeartbeats 400000 in
theorem exists_aeval_notMem_of_isIntegral {C Bo : Subalgebra kk F} (hCB : C ≤ Bo) (hint : ∀ b ∈ Bo, IsIntegral C b) (q : Ideal Bo) [q.IsPrime]
    {d : ℕ} (hd : Algebra.trdeg kk (FractionRing (Bo ⧸ q)) = d) :
    ∃ W : Fin d → C, ∀ Q : MvPolynomial (Fin d) kk, Q ≠ 0 → Subalgebra.inclusion hCB (MvPolynomial.aeval W Q) ∉ q := by
  letI := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EventuallyDvdUniformizerOfVertexValuations.inclusionAlgebra hCB
  haveI : IsScalarTower C Bo F := IsScalarTower.of_algebraMap_eq fun a => rfl
  haveI : IsScalarTower kk C Bo := IsScalarTower.of_algebraMap_eq fun a => rfl
  haveI : Algebra.IsIntegral C Bo := ⟨fun b =>
    (isIntegral_algebraMap_iff (A := Bo) (B := F)).1 (hint b b.2)⟩
  obtain ⟨W, hi⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EventuallyDvdUniformizerOfVertexValuations.exists_algebraicIndependent_of_isIntegral (C := C) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EventuallyDvdUniformizerOfVertexValuations.toResidueField q) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EventuallyDvdUniformizerOfVertexValuations.exists_eq_toResidueField_div q) hd
  refine ⟨W, fun Q hQ hmem => hQ ?_⟩
  rw [algebraicIndependent_iff] at hi
  apply hi Q
  rw [← Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EventuallyDvdUniformizerOfVertexValuations.toResidueField_eq_zero_iff, MvPolynomial.comp_aeval_apply, MvPolynomial.comp_aeval_apply] at hmem
  exact hmem

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EventuallyDvdUniformizerOfVertexValuations
