import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.ConstantsAndJacobianCut.MinimalGeneratorsEmbedding
open scoped BigOperators NNReal
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
universe u
section
variable {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem embedding_mem_span_image_of_mem_span (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) {S' : Subalgebra kk L.formField} {W : Subalgebra g.vE.integer K} (h : ∀ x ∈ S', L.incl x ∈ W) {a : Set L.formField} {x : L.formField}
    (hx : x ∈ Submodule.span S' a) : L.incl x ∈ Submodule.span W (L.incl '' a) := by
  induction hx using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul r x _ hx =>
    rw [Subalgebra.smul_def, smul_eq_mul, map_mul]
    have := Submodule.smul_mem _ (⟨L.incl r, h r r.2⟩ : W) hx
    rwa [Subalgebra.smul_def, smul_eq_mul] at this

theorem span_image_embedding_eq_of_span_eq (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) {S' : Subalgebra kk L.formField} {W : Subalgebra g.vE.integer K} (h : ∀ x ∈ S', L.incl x ∈ W) {a b : Set L.formField}
    (hab : Submodule.span S' a = Submodule.span S' b) : Submodule.span W (L.incl '' a) = Submodule.span W (L.incl '' b) := by
  apply le_antisymm <;> refine Submodule.span_le.2 ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.embedding_mem_span_image_of_mem_span L h (hab ▸ Submodule.subset_span hx)
  · rintro _ ⟨x, hx, rfl⟩
    exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.embedding_mem_span_image_of_mem_span L h (hab ▸ Submodule.subset_span hx)

theorem span_coe_span_eq_span_of_le {W R : Subalgebra g.vE.integer K} (h : W ≤ R) (T : Set K) :
    Submodule.span R ((Submodule.span W T : Submodule W K) : Set K) = Submodule.span R T :=
  le_antisymm (Submodule.span_le.2 fun _ hx => Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_span_of_valuationSubalgebra_le h T hx) (Submodule.span_mono Submodule.subset_span)

theorem mem_span_of_subalgebra_le {k' K' : Type u} [Field k'] [Field K'] [Algebra k' K'] {A R : Subalgebra k' K'} (h : A ≤ R) (T : Set K') {x : K'}
    (hx : x ∈ Submodule.span A T) : x ∈ Submodule.span R T := by
  induction hx using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span hx
  | zero => exact Submodule.zero_mem _
  | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
  | smul r x _ hx => exact Submodule.smul_mem _ (⟨r, h r.2⟩ : R) hx

theorem mulInvSpan_image_embedding_eq_spanImage (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) {W : Subalgebra g.vE.integer K} (hV : Desingularization.SemistableReduction.LevelSubrings.IsVertical g W) (hP : Desingularization.SemistableReduction.LevelSubrings.IsPointDefinedOver L W) (s : Finset L.formField) :
    Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.mulInvSpan W (L.incl '' (s : Set L.formField)) = L.spanImage W (Desingularization.SemistableReduction.SingularLocusIdeals.mulInvIdeal (L.comapSubalgebra W) (s : Set L.formField)) := by
  apply Set.Subset.antisymm
  · refine (Submodule.span_le.2 ?_ : Submodule.span W _ ≤ Submodule.span W (L.incl '' Desingularization.SemistableReduction.SingularLocusIdeals.mulInvIdeal (L.comapSubalgebra W) (s : Set L.formField)))
    rintro _ ⟨_, ⟨d, hd, rfl⟩, z, hz, rfl⟩
    have hzc : z ∈ Desingularization.SemistableReduction.LevelSubrings.fractionalColon (W : Set K) (L.spanImage W (s : Set L.formField)) := fun j hj =>
      Desingularization.SemistableReduction.LevelSubrings.mem_of_mem_span_of_subset W {j | z * j ∈ W} _ (by show z * 0 ∈ W; rw [mul_zero]; exact W.zero_mem)
        (fun a ha b hb => by show z * (a + b) ∈ W; rw [mul_add]; exact W.add_mem ha hb)
        (fun r hr a ha => by show z * (r * a) ∈ W; rw [mul_left_comm]; exact W.mul_mem hr ha) (fun x hx => hz x hx) j hj
    have hlev := Desingularization.SemistableReduction.LevelSubrings.fractionalColonDefinedOver kk g K L W (Or.inr ⟨hV, hP⟩) (W : Set K) s (Desingularization.SemistableReduction.LevelSubrings.isIdealDefinedOver_self L W)
    have hz' := (Desingularization.SemistableReduction.LevelSubrings.mem_iff_mem_span_comapSet_of_isIdealDefinedOver hlev z).1 hzc
    have key : ∀ z ∈ Submodule.span W (L.incl '' L.comapSet (Desingularization.SemistableReduction.LevelSubrings.fractionalColon (W : Set K) (L.spanImage W (s : Set L.formField)))),
        z * L.incl d ∈ Submodule.span W (L.incl '' Desingularization.SemistableReduction.SingularLocusIdeals.mulInvIdeal (L.comapSubalgebra W) (s : Set L.formField)) := by
      intro z hz
      induction hz using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨z₀, hz₀, rfl⟩ := hx
        rw [← map_mul]
        refine Submodule.subset_span ⟨_, Submodule.subset_span ⟨d, hd, z₀, fun d' hd' => ?_, rfl⟩, rfl⟩
        show L.incl (z₀ * d') ∈ W
        rw [map_mul]
        exact hz₀ _ (Submodule.subset_span ⟨d', hd', rfl⟩)
      | zero => rw [zero_mul]; exact Submodule.zero_mem _
      | add x y _ _ hx hy => rw [add_mul]; exact Submodule.add_mem _ hx hy
      | smul r x _ hx =>
        rw [Subalgebra.smul_def, smul_eq_mul, mul_assoc]
        have := Submodule.smul_mem _ r hx
        rwa [Subalgebra.smul_def, smul_eq_mul] at this
    exact key z hz'
  · refine (Submodule.span_le.2 ?_ : Submodule.span W (L.incl '' Desingularization.SemistableReduction.SingularLocusIdeals.mulInvIdeal (L.comapSubalgebra W) (s : Set L.formField)) ≤ Submodule.span W _)
    rintro _ ⟨x, hx, rfl⟩
    have hx' : x ∈ Submodule.span (L.comapSubalgebra W) {x | ∃ δ ∈ (s : Set L.formField), ∃ z : L.formField, (∀ δ' ∈ (s : Set L.formField), z * δ' ∈ L.comapSubalgebra W) ∧ x = z * δ} := hx
    refine Submodule.span_le.2 ?_ (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.embedding_mem_span_image_of_mem_span L (S' := L.comapSubalgebra W) (W := W) (fun _ h => h) hx')
    rintro _ ⟨_, ⟨d, hd, z, hz, rfl⟩, rfl⟩
    refine Submodule.subset_span ⟨L.incl d, ⟨d, hd, rfl⟩, L.incl z, ?_, map_mul _ _ _⟩
    rintro _ ⟨d', hd', rfl⟩
    rw [← map_mul]; exact hz d' hd'

theorem dominates_comapSubalgebra (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) {R R₀ : Subalgebra g.vE.integer K} (h : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.Dominates R R₀) : Desingularization.LogRegularModels.Dominates (L.comapSubalgebra R) (L.comapSubalgebra R₀) :=
  ⟨fun _ hx => h.1 hx, fun x hx => (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_nonUnits_comapSubalgebra_iff L R x).2 (h.2 ((Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_nonUnits_comapSubalgebra_iff L R₀ x).1 hx))⟩

theorem isVertical_of_dominates {R R₀ : Subalgebra g.vE.integer K} (h : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.Dominates R R₀) (hv : Desingularization.SemistableReduction.LevelSubrings.IsVertical g R) : Desingularization.SemistableReduction.LevelSubrings.IsVertical g R₀ :=
  ⟨R₀.algebraMap_mem (⟨g.π, g.π_lt.le⟩ : g.vE.integer), fun hu => hv.2 ⟨h.1 hu.1, hu.2.1, h.1 hu.2.2⟩⟩

variable {ResField : Type u} [Field ResField] [Algebra g.Eb ResField] (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (LT : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g ResField) {ξ : Subalgebra g.vE.integer K}
  (ρ : ξ →ₐ[g.vE.integer] ResField) (ρs : L.comapSubalgebra ξ →ₐ[kk] LT.formField)

theorem liesOverPoint_comapSubalgebra_of_liesOver (hρ : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.IsResidueMap ξ ρ) (tie : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ResidueMapsCompatible L LT ρ ρs) {X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K} {BX : Desingularization.LogRegularModels.Model kk L.formField}
    {R₀ : Subalgebra g.vE.integer ResField} {P : Subalgebra g.vE.integer K} (hb : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.LiesOver X ρ R₀ P) (hPl : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsLocalSubalgebra P)
    (hPB : L.comapSubalgebra P ∈ BX) : Desingularization.SemistableReduction.SingularLocusIdeals.LiesOverPoint BX ρs (LT.comapSubalgebra R₀) (L.comapSubalgebra P) := by
  obtain ⟨-, hPξ, hdle, hdN⟩ := hb
  refine ⟨hPB, fun _ hx => hPξ hx, ?_, ?_⟩
  · rintro _ ⟨f, hf, rfl⟩
    show LT.incl (ρs f) ∈ R₀
    rw [tie]
    exact hdle ⟨L.comapSubalgebraHom ξ f, hf, rfl⟩
  · rintro _ ⟨⟨f, hf, rfl⟩, hnu⟩
    refine (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_nonUnits_comapSubalgebra_iff LT R₀ _).2 (hdN ⟨?_, fun hu => hnu ?_⟩)
    · exact ⟨L.comapSubalgebraHom ξ f, hf, (tie f).symm⟩
    · obtain ⟨-, hne0, h, hhP, hh⟩ := hu
      have hne : LT.incl (ρs f) ≠ 0 := hne0
      have hfP : L.incl (f : L.formField) ∈ P := hf
      have hhP' : (h : K) ∈ P := hhP
      have h1 : ρ (L.comapSubalgebraHom ξ f * h - 1) = 0 := by
        have hh' : ρ h = (LT.incl (ρs f))⁻¹ := hh
        rw [map_sub, map_mul, map_one, hh', ← tie, mul_inv_cancel₀ hne, sub_self]
      have h2 : ¬ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn ξ (L.incl (f : L.formField) * h - 1) := (hρ.2 _).1 h1
      have h3 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn P (L.incl (f : L.formField) * h) := by
        rcases hPl _ (P.mul_mem hfP hhP') with h3 | h3
        · exact h3
        · exfalso; apply h2
          refine ⟨ξ.sub_mem (ξ.mul_mem (hPξ hfP) h.2) ξ.one_mem, ?_, ?_⟩
          · intro h0; apply h3.2.1; rw [← neg_sub, h0, neg_zero]
          · have : (L.incl (f : L.formField) * h - 1)⁻¹ = -(1 - L.incl (f : L.formField) * h)⁻¹ := by rw [← neg_sub, inv_neg]
            rw [this]; exact ξ.neg_mem (hPξ h3.2.2)
      have hfU : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn P (L.incl (f : L.formField)) := by
        refine ⟨hfP, left_ne_zero_of_mul h3.2.1, ?_⟩
        have : (L.incl (f : L.formField))⁻¹ = h * (L.incl (f : L.formField) * h)⁻¹ := by
          rw [mul_inv, mul_comm (L.incl (f : L.formField))⁻¹, ← mul_assoc, mul_inv_cancel₀ (right_ne_zero_of_mul h3.2.1), one_mul]
        rw [this]; exact P.mul_mem hhP' h3.2.2
      have hfU' := (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isUnitIn_comapSubalgebra_of_integer_iff L P (f : L.formField)).2 hfU
      have hinvξ : (f : L.formField)⁻¹ ∈ L.comapSubalgebra ξ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.liesOverPoint_comapSubalgebra_of_liesOver.mem_comapSubalgebra_of_le hPξ hfU'.2.2
      refine ⟨⟨f, hf, rfl⟩, (map_ne_zero LT.incl).1 hne, ⟨⟨(f : L.formField)⁻¹, hinvξ⟩, hfU'.2.2, ?_⟩⟩
      have h5 : ρs f * ρs ⟨(f : L.formField)⁻¹, hinvξ⟩ = 1 := by
        rw [← map_mul]
        have : f * (⟨(f : L.formField)⁻¹, hinvξ⟩ : L.comapSubalgebra ξ) = 1 := Subtype.ext (mul_inv_cancel₀ hfU'.2.1)
        rw [this, map_one]
      exact eq_inv_of_mul_eq_one_right h5
where mem_comapSubalgebra_of_le {P ξ : Subalgebra g.vE.integer K} (h : P ≤ ξ) {x : L.formField} (hx : x ∈ L.comapSubalgebra P) : x ∈ L.comapSubalgebra ξ := h hx
end
end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
