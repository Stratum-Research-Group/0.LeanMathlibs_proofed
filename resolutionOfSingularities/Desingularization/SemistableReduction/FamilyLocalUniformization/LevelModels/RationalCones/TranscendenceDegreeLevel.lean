import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.RationalCones.MaximalIdealLevelGenerated
open Cardinal

universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings

section
variable {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem _root_.Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm.embedding_injective (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) : Function.Injective L.incl := L.incl.injective

noncomputable def _root_.Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm.baseMap (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (x : L.E) : L.formField := (L.base x x.2).choose

theorem _root_.Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm.embedding_baseMap (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (x : L.E) : L.incl (L.baseMap x) = algebraMap g.Eb K x :=
  (L.base x x.2).choose_spec

noncomputable def _root_.Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm.baseRingHom (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) : L.E →+* L.formField where
  toFun := L.baseMap
  map_one' := L.embedding_injective (by rw [L.embedding_baseMap, map_one]; simp)
  map_mul' a b := L.embedding_injective (by rw [map_mul, L.embedding_baseMap, L.embedding_baseMap, L.embedding_baseMap]; simp)
  map_zero' := L.embedding_injective (by rw [L.embedding_baseMap, map_zero]; simp)
  map_add' a b := L.embedding_injective (by rw [map_add, L.embedding_baseMap, L.embedding_baseMap, L.embedding_baseMap]; simp)

theorem _root_.Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm.embedding_baseRingHom (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (x : L.E) : L.incl (L.baseRingHom x) = algebraMap g.Eb K x :=
  L.embedding_baseMap x

noncomputable def _root_.Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm.baseAlgebra (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) : Algebra L.E L.formField := L.baseRingHom.toAlgebra

theorem _root_.Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm.isScalarTower (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) : letI := L.baseAlgebra; IsScalarTower kk L.E L.formField := by
  letI := L.baseAlgebra
  refine IsScalarTower.of_algebraMap_eq fun c => L.embedding_injective ?_
  rw [L.compat]
  show _ = L.incl (L.baseRingHom _)
  rw [L.embedding_baseRingHom]
  rfl

theorem trdeg_formField_eq_trdeg_add_one (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) :
    letI := L.baseAlgebra; Algebra.trdeg kk L.E + Algebra.trdeg L.E L.formField = Algebra.trdeg kk L.formField := by
  letI := L.baseAlgebra
  haveI := L.isScalarTower
  have : FaithfulSMul kk L.E :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (RingHom.injective _)
  have : FaithfulSMul L.E L.formField :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (RingHom.injective _)
  exact _root_.trdeg_add_eq kk L.E (A := L.formField)

theorem trdeg_subfield_eq_one_of_trdeg_carrier_eq_one (h : Algebra.trdeg kk g.Eb = 1) (L : Desingularization.SemistableReduction.LevelSubrings.DiscretelyValuedSubfield g) : Algebra.trdeg kk L.E = 1 := by
  have : Algebra.IsAlgebraic L.E g.Eb :=
    ⟨fun x => IsAlgebraic.tower_top_of_subalgebra_le (A := g.E₀.toSubalgebra)
      (B := L.E.toSubalgebra) L.le (g.algc x)⟩
  have : FaithfulSMul kk L.E :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (RingHom.injective _)
  have h2 := _root_.trdeg_add_eq kk L.E (A := g.Eb)
  rw [_root_.trdeg_eq_zero (R := L.E) (A := g.Eb), add_zero, h] at h2
  exact h2

end

section
variable {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem linearIndependent_embedding_comp_fin (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (n : ℕ) (f : Fin n → L.formField)
    (hf : letI := L.baseAlgebra; LinearIndependent L.E f) : LinearIndependent g.Eb (L.incl ∘ f) := by
  letI := L.baseAlgebra
  rw [Fintype.linearIndependent_iff] at hf ⊢
  intro c hc
  by_contra hne
  push_neg at hne
  obtain ⟨e, heE, ⟨i, hi⟩, hsum⟩ := L.ld n f c (by simpa [Algebra.smul_def] using hc) hne
  have h0 := hf (fun j => ⟨e j, heE j⟩) (L.embedding_injective ?_) i
  · exact hi (congrArg Subtype.val h0)
  · rw [map_zero, map_sum, ← hsum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Algebra.smul_def, map_mul]
    exact congrArg (· * L.incl (f j)) (L.embedding_baseRingHom _)

theorem linearIndependent_embedding_comp (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) {ι : Type*} (f : ι → L.formField)
    (hf : letI := L.baseAlgebra; LinearIndependent L.E f) : LinearIndependent g.Eb (L.incl ∘ f) := by
  letI := L.baseAlgebra
  rw [linearIndependent_iff_finset_linearIndependent] at hf ⊢
  intro s
  have h1 := (linearIndependent_equiv s.equivFin.symm).mpr (hf s)
  exact (linearIndependent_equiv s.equivFin.symm).mp (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.linearIndependent_embedding_comp_fin L _ _ h1)
end

section
variable {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem algebraicIndependent_embedding_comp (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) {ι : Type*} (x : ι → L.formField)
    (hx : letI := L.baseAlgebra; AlgebraicIndependent L.E x) :
    AlgebraicIndependent g.Eb (L.incl ∘ x) := by
  letI := L.baseAlgebra
  have hm : LinearIndependent L.E
      (fun m : ι →₀ ℕ => MvPolynomial.aeval x (MvPolynomial.monomial m (1 : L.E))) := by
    have := (MvPolynomial.basisMonomials ι L.E).linearIndependent.map'
      (MvPolynomial.aeval x).toLinearMap (LinearMap.ker_eq_bot.mpr hx)
    simp only [MvPolynomial.coe_basisMonomials] at this
    exact this
  have hm' := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.linearIndependent_embedding_comp L _ hm
  rw [linearIndependent_iff'] at hm'
  rw [algebraicIndependent_iff]
  intro p hp
  have hsum : ∑ m ∈ p.support, p.coeff m •
      (L.incl ∘ fun m : ι →₀ ℕ => MvPolynomial.aeval x (MvPolynomial.monomial m (1 : L.E))) m
        = 0 := by
    rw [← hp]
    conv_rhs => rw [p.as_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp [MvPolynomial.aeval_monomial, Finsupp.prod, map_prod, map_pow, Algebra.smul_def]
  ext m
  by_cases hmem : m ∈ p.support
  · simpa using hm' p.support (fun m => p.coeff m) hsum m hmem
  · simpa using hmem
end

section
variable {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem isAlgebraic_adjoin_embedding_transcendenceBasis (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (s : Set L.formField)
    (hs : letI := L.baseAlgebra; IsTranscendenceBasis L.E ((↑) : s → L.formField)) :
    Algebra.IsAlgebraic (Algebra.adjoin g.Eb (Set.range (L.incl ∘ ((↑) : s → L.formField)))) K := by
  letI := L.baseAlgebra
  rw [← IntermediateField.isAlgebraic_adjoin_iff_top]
  set F' := IntermediateField.adjoin g.Eb (Set.range (L.incl ∘ ((↑) : s → L.formField)))
  let T : Subalgebra L.E L.formField :=
    { carrier := {z | L.incl z ∈ F'}
      mul_mem' := fun {a b} ha hb => by
        simp only [Set.mem_setOf_eq, map_mul] at *; exact F'.mul_mem ha hb
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_setOf_eq, map_add] at *; exact F'.add_mem ha hb
      algebraMap_mem' := fun e => by
        show L.incl (L.baseRingHom e) ∈ F'
        rw [L.embedding_baseRingHom]; exact F'.algebraMap_mem _ }
  have hA0 : Algebra.adjoin L.E (Set.range ((↑) : s → L.formField)) ≤ T :=
    Algebra.adjoin_le fun z ⟨b, hb⟩ => hb ▸ IntermediateField.subset_adjoin _ _ ⟨b, rfl⟩
  set adjoinBasis := Algebra.adjoin L.E (Set.range ((↑) : s → L.formField))
  let φ : adjoinBasis →+* F' :=
    { toFun := fun a => ⟨L.incl a, hA0 a.2⟩
      map_one' := by ext; simp
      map_mul' := fun a b => by ext; simp
      map_zero' := by ext; simp
      map_add' := fun a b => by ext; simp }
  have hφ : (algebraMap F' K).comp φ = L.incl.comp (algebraMap adjoinBasis L.formField) := by ext; rfl
  have hφi : Function.Injective φ := fun a b h =>
    Subtype.ext (L.embedding_injective (congrArg Subtype.val h))
  have halg : ∀ y : L.formField, IsAlgebraic F' (L.incl y) := by
    intro y
    obtain ⟨p, hp0, hpy⟩ := hs.isAlgebraic.isAlgebraic y
    refine ⟨p.map φ, (Polynomial.map_ne_zero_iff hφi).mpr hp0, ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, hφ, ← Polynomial.hom_eval₂,
      ← Polynomial.aeval_def, hpy, map_zero]
  let C := algebraicClosure F' K
  have hC : ∀ z : K, IsAlgebraic F' z → z ∈ C := fun z hz => mem_algebraicClosure_iff.mpr hz
  refine ⟨fun x => ?_⟩
  suffices x ∈ C from mem_algebraicClosure_iff.mp this
  obtain ⟨n, c, f, rfl⟩ := L.gen x
  refine C.sum_mem fun i _ => C.mul_mem ?_ (hC _ (halg (f i)))
  exact C.algebraMap_mem ⟨algebraMap g.Eb K (c i), F'.algebraMap_mem (c i)⟩
end

def TrdegBaseEqOne : Prop :=
  ∀ (kk : Type u) [Field kk] [IsAlgClosed kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk), Algebra.trdeg kk g.Eb = 1

def TrdegLevelEqBase : Prop :=
  ∀ (kk : Type u) [Field kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) (K : Type u) [Field K] [Algebra g.Eb K] (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K),
  letI := L.baseAlgebra; Algebra.trdeg L.E L.formField = Algebra.trdeg g.Eb K

section
variable {kk : Type u} [Field kk]

theorem transcendental_uniformizer [IsAlgClosed kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) : Transcendental kk g.π := by
  intro h
  have hm := minpoly.monic h.isIntegral
  have hd := IsAlgClosed.degree_eq_one_of_irreducible kk (minpoly.irreducible h.isIntegral)
  have hnd : (minpoly kk g.π).natDegree = 1 := Polynomial.natDegree_eq_of_degree_eq_some hd
  have he := minpoly.aeval kk g.π
  rw [hm.eq_X_add_C hnd] at he
  simp only [map_add, Polynomial.aeval_X, Polynomial.aeval_C] at he
  have hπ : g.π = algebraMap kk g.Eb (-(minpoly kk g.π).coeff 0) := by
    rw [map_neg]; exact eq_neg_of_add_eq_zero_left he
  have hc0 : -(minpoly kk g.π).coeff 0 ≠ 0 := by
    intro h0; rw [h0, map_zero] at hπ; exact g.π_ne hπ
  have h1 := g.triv _ hc0
  rw [← hπ] at h1
  exact absurd g.π_lt (by rw [h1]; exact lt_irrefl 1)

theorem isAlgebraic_carrier_adjoin_uniformizer (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) :
    Algebra.IsAlgebraic (IntermediateField.adjoin kk ({g.π} : Set g.Eb)) g.Eb := by
  set F := IntermediateField.adjoin kk ({g.π} : Set g.Eb)
  let M : IntermediateField F g.Eb := IntermediateField.adjoin F (g.E₀ : Set g.Eb)
  haveI hM : Algebra.IsAlgebraic F M :=
    IntermediateField.isAlgebraic_adjoin fun x hx => (g.tr1 x hx).isIntegral
  have hle : g.E₀.toSubalgebra ≤ (M.restrictScalars kk).toSubalgebra := fun x hx =>
    IntermediateField.subset_adjoin F _ hx
  refine ⟨fun x => ?_⟩
  have hx : IsAlgebraic M x := IsAlgebraic.tower_top_of_subalgebra_le hle (g.algc x)
  exact hx.restrictScalars F

theorem trdegBaseEqOne : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.TrdegBaseEqOne.{u} := by
  intro kk _ _ g
  have hA := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isAlgebraic_carrier_adjoin_uniformizer g
  rw [IntermediateField.isAlgebraic_adjoin_iff_top] at hA
  have hi : AlgebraicIndependent kk (fun _ : PUnit.{u+1} => g.π) :=
    algebraicIndependent_unique_type_iff.mpr (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.transcendental_uniformizer g)
  have hB : IsTranscendenceBasis kk (fun _ : PUnit.{u+1} => g.π) := by
    rw [hi.isTranscendenceBasis_iff_isAlgebraic, Set.range_const]; exact hA
  rw [← hB.cardinalMk_eq_trdeg, Cardinal.mk_fintype, Fintype.card_punit, Nat.cast_one]
end

theorem trdegLevelEqSucc_of_trdegBaseEqOne (h1 : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.TrdegBaseEqOne.{u}) (h2 : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.TrdegLevelEqBase.{u}) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.TrdegLevelEqSucc.{u} := by
  intro p _ kk _ _ _ g K _ _ L _
  rw [← Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.trdeg_formField_eq_trdeg_add_one L, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.trdeg_subfield_eq_one_of_trdeg_carrier_eq_one (h1 kk g) L.toDiscretelyValuedSubfield, h2 kk g K L, add_comm]

theorem trdegLevelEqBase : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.TrdegLevelEqBase.{u} := by
  intro kk _ g K _ _ L
  letI := L.baseAlgebra
  haveI : FaithfulSMul L.E L.formField :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (RingHom.injective _)
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis L.E L.formField
  have hB : IsTranscendenceBasis g.Eb (L.incl ∘ ((↑) : s → L.formField)) :=
    (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.algebraicIndependent_embedding_comp L _ hs.1).isTranscendenceBasis_iff_isAlgebraic.mpr (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isAlgebraic_adjoin_embedding_transcendenceBasis L s hs)
  rw [← hs.cardinalMk_eq_trdeg, ← hB.cardinalMk_eq_trdeg]

theorem trdegLevelEqSucc : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.TrdegLevelEqSucc.{u} := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.trdegLevelEqSucc_of_trdegBaseEqOne Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.trdegBaseEqOne Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.trdegLevelEqBase

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
