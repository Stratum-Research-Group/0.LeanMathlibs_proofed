import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IdealFormsOnCharts
universe u
namespace Desingularization.SemistableReduction.LevelIdeals

variable {kk : Type u} [Field kk] {g : RankOneBase kk} {B B' : Subfield g.Eb} {K : Type u} [Field K] [Algebra g.Eb K]

def SubfieldCompositum.compositum (F : FunctionFieldFormOver g B' K) (E' : Subfield g.Eb) : Subfield K :=
  Subfield.closure (Set.range F.incl ∪ algebraMap g.Eb K '' (E' : Set g.Eb))

theorem SubfieldCompositum.inclusion_mem_compositum (F : FunctionFieldFormOver g B' K) (E' : Subfield g.Eb) (y : F.FormField) : F.incl y ∈ SubfieldCompositum.compositum F E' :=
  Subfield.subset_closure (Or.inl ⟨y, rfl⟩)

theorem SubfieldCompositum.algebraMap_mem_compositum (F : FunctionFieldFormOver g B' K) (E' : Subfield g.Eb) (x : g.Eb) (hx : x ∈ E') :
    algebraMap g.Eb K x ∈ SubfieldCompositum.compositum F E' :=
  Subfield.subset_closure (Or.inr ⟨x, hx, rfl⟩)

theorem SubfieldCompositum.compositum_le (F : FunctionFieldFormOver g B' K) (E' : Subfield g.Eb) (T : Subfield K) (h1 : ∀ y, F.incl y ∈ T)
    (h2 : ∀ x ∈ E', algebraMap g.Eb K x ∈ T) : SubfieldCompositum.compositum F E' ≤ T := by
  refine Subfield.closure_le.mpr ?_
  rintro _ (⟨y, rfl⟩ | ⟨x, hx, rfl⟩)
  · exact h1 y
  · exact h2 x hx

theorem SubfieldCompositum.inclusion_eq_sum_basis_repr (F : FunctionFieldFormOver g B' K) {ι : Type u} (b : Module.Basis ι F.E F.FormField) (f : F.FormField) :
    F.incl f = (b.repr f).sum fun j a => algebraMap g.Eb K (a : g.Eb) * F.incl (b j) := by
  conv_lhs => rw [← b.linearCombination_repr f, Finsupp.linearCombination_apply]
  rw [map_finsuppSum]
  refine Finsupp.sum_congr fun j _ => ?_
  rw [Algebra.smul_def, map_mul, F.compat]

theorem SubfieldCompositum.linearIndependent_inclusion_basis (F : FunctionFieldFormOver g B' K) {ι : Type u} (b : Module.Basis ι F.E F.FormField) :
    LinearIndependent g.Eb fun j => F.incl (b j) := by
  classical
  rw [linearIndependent_iff']
  intro s c hs i hi
  by_contra hne
  let e := s.equivFin
  have hsum : ∑ k : Fin s.card, algebraMap g.Eb K (c (e.symm k)) * F.incl (b (e.symm k)) = 0 := by
    rw [Equiv.sum_comp e.symm (fun x : s => algebraMap g.Eb K (c x) * F.incl (b x)),
      Finset.sum_coe_sort s (fun x => algebraMap g.Eb K (c x) * F.incl (b x)), ← hs]
    exact Finset.sum_congr rfl fun x _ => (Algebra.smul_def _ _).symm
  obtain ⟨d, hdE, ⟨k0, hk0⟩, hd⟩ := F.ld s.card (fun k => b (e.symm k)) (fun k => c (e.symm k)) hsum
    ⟨e ⟨i, hi⟩, by simpa using hne⟩
  have hinj : Function.Injective fun k : Fin s.card => ((e.symm k : s) : ι) :=
    Subtype.val_injective.comp e.symm.injective
  have hli := b.linearIndependent.comp _ hinj
  have h0 : ∑ k : Fin s.card, (⟨d k, hdE k⟩ : F.E) • b (e.symm k) = 0 := by
    apply F.incl.injective
    rw [map_sum, map_zero, ← hd]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Algebra.smul_def, map_mul, F.compat]
  have := Fintype.linearIndependent_iff.1 hli (fun k => (⟨d k, hdE k⟩ : F.E)) h0 k0
  exact hk0 (congrArg Subtype.val this)

theorem SubfieldCompositum.top_le_span_inclusion_basis (F : FunctionFieldFormOver g B' K) {ι : Type u} (b : Module.Basis ι F.E F.FormField) :
    ⊤ ≤ Submodule.span g.Eb (Set.range fun j => F.incl (b j)) := by
  intro x _
  obtain ⟨n, c, f, rfl⟩ := F.gen x
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [← Algebra.smul_def]
  refine Submodule.smul_mem _ _ ?_
  rw [SubfieldCompositum.inclusion_eq_sum_basis_repr F b, Finsupp.sum]
  refine Submodule.sum_mem _ fun j _ => ?_
  rw [← Algebra.smul_def]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

theorem SubfieldCompositum.exists_addMonoidHom_extend_of_linear (F : FunctionFieldFormOver g B' K) (l : g.Eb →+ g.Eb) (hl : ∀ a ∈ F.E, ∀ c, l (a * c) = a * l c) :
    ∃ Λ : K →+ K, ∀ (c : g.Eb) (f : F.FormField), Λ (algebraMap g.Eb K c * F.incl f) = algebraMap g.Eb K (l c) * F.incl f := by
  classical
  let b := Module.Basis.ofVectorSpace F.E F.FormField
  let bK : Module.Basis _ g.Eb K := Module.Basis.mk (SubfieldCompositum.linearIndependent_inclusion_basis F b) (SubfieldCompositum.top_le_span_inclusion_basis F b)
  have hrepr : ∀ f : F.FormField, bK.repr (F.incl f) = (b.repr f).mapRange (fun a : F.E => (a : g.Eb)) rfl := by
    intro f
    have h : F.incl f = Finsupp.linearCombination g.Eb bK ((b.repr f).mapRange (fun a : F.E => (a : g.Eb)) rfl) := by
      rw [Finsupp.linearCombination_apply, Finsupp.sum_mapRange_index (h := fun i (a : g.Eb) => a • bK i) (fun j => zero_smul _ _), SubfieldCompositum.inclusion_eq_sum_basis_repr F b]
      refine Finsupp.sum_congr fun j _ => ?_
      rw [Module.Basis.mk_apply, Algebra.smul_def]
    rw [h, Module.Basis.repr_linearCombination]
  refine ⟨(bK.repr.symm.toLinearMap.toAddMonoidHom).comp
    ((Finsupp.mapRange.addMonoidHom l).comp bK.repr.toLinearMap.toAddMonoidHom), fun c f => ?_⟩
  show bK.repr.symm (Finsupp.mapRange l l.map_zero (bK.repr (algebraMap g.Eb K c * F.incl f))) = _
  rw [← Algebra.smul_def, map_smul, ← Algebra.smul_def]
  have h2 : Finsupp.mapRange l l.map_zero (c • bK.repr (F.incl f)) = l c • bK.repr (F.incl f) := by
    ext j
    rw [Finsupp.mapRange_apply, Finsupp.smul_apply, Finsupp.smul_apply, hrepr, Finsupp.mapRange_apply, smul_eq_mul,
      smul_eq_mul, mul_comm, hl _ (b.repr f j).2, mul_comm]
  rw [h2, map_smul, LinearEquiv.symm_apply_apply]

theorem SubfieldCompositum.exists_nontrivial_relation_with_coeffs_in_subfield (F : FunctionFieldFormOver g B' K) (E' : Subfield g.Eb) (h : F.E ≤ E') (n : ℕ) (f : Fin n → K)
    (hf : ∀ i, f i ∈ SubfieldCompositum.compositum F E') (c : Fin n → g.Eb) (hs : ∑ i, algebraMap g.Eb K (c i) * f i = 0)
    (hc : ∃ i, c i ≠ 0) :
    ∃ e : Fin n → g.Eb, (∀ i, e i ∈ E') ∧ (∃ i, e i ≠ 0) ∧ ∑ i, algebraMap g.Eb K (e i) * f i = 0 := by
  obtain ⟨i0, hi0⟩ := hc
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual E' g.Eb, φ (c i0) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hi0 ((Module.forall_dual_apply_eq_zero_iff E' (c i0)).1 hcon)
  let l : g.Eb →+ g.Eb := (E'.subtype : E' →+* g.Eb).toAddMonoidHom.comp φ.toAddMonoidHom
  have hl : ∀ a ∈ E', ∀ x, l (a * x) = a * l x := by
    intro a ha x
    have h2 : φ (a * x) = (⟨a, ha⟩ : E') * φ x := φ.map_smul (⟨a, ha⟩ : E') x
    show ((φ (a * x) : E') : g.Eb) = a * ((φ x : E') : g.Eb)
    rw [h2]; rfl
  obtain ⟨Λ, hΛ⟩ := SubfieldCompositum.exists_addMonoidHom_extend_of_linear F l fun a ha => hl a (h ha)
  let S : Subfield K :=
    { carrier := {t | ∀ z, Λ (t * z) = t * Λ z}
      mul_mem' := fun {a b} ha hb z => by
        rw [mul_assoc, ha (b * z), hb z, mul_assoc]
      one_mem' := fun z => by rw [one_mul, one_mul]
      add_mem' := fun {a b} ha hb z => by
        rw [add_mul, map_add, ha z, hb z, add_mul]
      zero_mem' := fun z => by rw [zero_mul, zero_mul, map_zero]
      neg_mem' := fun {a} ha z => by
        rw [neg_mul, map_neg, ha z, neg_mul]
      inv_mem' := fun a ha z => by
        by_cases h0 : a = 0
        · rw [h0, inv_zero, zero_mul, zero_mul, map_zero]
        · have h1 := ha (a⁻¹ * z)
          rw [mul_inv_cancel_left₀ h0] at h1
          rw [h1, inv_mul_cancel_left₀ h0] }
  have hmem : ∀ t ∈ S, ∀ z, Λ (t * z) = t * Λ z := fun t ht => ht
  have key : ∀ t : K, (∀ (x : g.Eb) (y : F.FormField), Λ (t * (algebraMap g.Eb K x * F.incl y)) =
      t * Λ (algebraMap g.Eb K x * F.incl y)) → t ∈ S := by
    intro t ht z
    obtain ⟨m, x, y, rfl⟩ := F.gen z
    rw [Finset.mul_sum, map_sum, map_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => ht _ _
  have hS : SubfieldCompositum.compositum F E' ≤ S := by
    refine SubfieldCompositum.compositum_le F E' S (fun y' => key _ fun x y => ?_) (fun a ha => key _ fun x y => ?_)
    · have e1 : F.incl y' * (algebraMap g.Eb K x * F.incl y) = algebraMap g.Eb K x * F.incl (y' * y) := by
        rw [map_mul]; ring
      rw [e1, hΛ, hΛ, map_mul]; ring
    · have e1 : algebraMap g.Eb K a * (algebraMap g.Eb K x * F.incl y) = algebraMap g.Eb K (a * x) * F.incl y := by
        rw [map_mul]; ring
      rw [e1, hΛ, hΛ, hl a ha, map_mul]; ring
  have hΛ1 : ∀ x, Λ (algebraMap g.Eb K x) = algebraMap g.Eb K (l x) := by
    intro x
    have h1 := hΛ x 1
    rwa [map_one, mul_one, mul_one] at h1
  refine ⟨fun i => l (c i), fun i => (φ (c i)).2, ⟨i0, fun h0 => hφ (Subtype.ext h0)⟩, ?_⟩
  have h3 := congrArg Λ hs
  rw [map_sum, map_zero] at h3
  rw [← h3]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm (algebraMap g.Eb K (c i)), hmem _ (hS (hf i)), hΛ1, mul_comm]

noncomputable def SubfieldCompositum.constantsToCompositum (F : FunctionFieldFormOver g B' K) (E' : Subfield g.Eb) : E' →+* SubfieldCompositum.compositum F E' :=
  ((algebraMap g.Eb K).comp E'.subtype).codRestrict (SubfieldCompositum.compositum F E') fun c => SubfieldCompositum.algebraMap_mem_compositum F E' c c.2

theorem SubfieldCompositum.compositum_fg (F : FunctionFieldFormOver g B' K) (E' : Subfield g.Eb) (h : F.E ≤ E') :
    letI := (SubfieldCompositum.constantsToCompositum F E').toAlgebra
    ∃ s : Finset (SubfieldCompositum.compositum F E'), IntermediateField.adjoin E' (s : Set (SubfieldCompositum.compositum F E')) = ⊤ := by
  letI := (SubfieldCompositum.constantsToCompositum F E').toAlgebra
  classical
  obtain ⟨sK, hK⟩ := F.fg
  refine ⟨sK.image fun y => (⟨F.incl y, SubfieldCompositum.inclusion_mem_compositum F E' y⟩ : SubfieldCompositum.compositum F E'), ?_⟩
  set A := IntermediateField.adjoin E'
    ((sK.image fun y => (⟨F.incl y, SubfieldCompositum.inclusion_mem_compositum F E' y⟩ : SubfieldCompositum.compositum F E') : Finset _) : Set (SubfieldCompositum.compositum F E')) with hA
  have halg : ∀ x (hx : x ∈ E'), algebraMap g.Eb K x ∈ A.toSubfield.map (SubfieldCompositum.compositum F E').subtype :=
    fun x hx => ⟨algebraMap E' (SubfieldCompositum.compositum F E') ⟨x, hx⟩, A.algebraMap_mem _, rfl⟩
  have h1 : ∀ y : F.FormField, F.incl y ∈ A.toSubfield.map (SubfieldCompositum.compositum F E').subtype := by
    intro y
    have hle : (IntermediateField.adjoin F.E (sK : Set F.FormField)).toSubfield ≤
        (A.toSubfield.map (SubfieldCompositum.compositum F E').subtype).comap F.incl := by
      rw [IntermediateField.adjoin_toSubfield]
      refine Subfield.closure_le.mpr ?_
      rintro _ (⟨c, rfl⟩ | hy)
      · show F.incl (algebraMap F.E F.FormField c) ∈ A.toSubfield.map (SubfieldCompositum.compositum F E').subtype
        rw [F.compat]; exact halg _ (h c.2)
      · exact ⟨⟨F.incl _, SubfieldCompositum.inclusion_mem_compositum F E' _⟩, IntermediateField.subset_adjoin _ _
          (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨_, hy, rfl⟩)), rfl⟩
    apply hle
    show y ∈ IntermediateField.adjoin F.E (sK : Set F.FormField)
    rw [hK]; trivial
  have hle : SubfieldCompositum.compositum F E' ≤ A.toSubfield.map (SubfieldCompositum.compositum F E').subtype := SubfieldCompositum.compositum_le F E' _ h1 halg
  refine eq_top_iff.mpr fun z _ => ?_
  obtain ⟨y, hy, hyz⟩ := hle z.2
  have : y = z := Subtype.ext hyz
  rw [← this]; exact hy

theorem SubfieldCompositum.exists_functionFieldFormOver_fieldRange_eq_compositum (F : FunctionFieldFormOver g B' K) (M : DiscreteSubfieldOver g B) (h : F.E ≤ M.E) :
    ∃ N : FunctionFieldFormOver g B K, N.toDiscreteSubfieldOver = M ∧ N.incl.fieldRange = SubfieldCompositum.compositum F M.E := by
  letI := (SubfieldCompositum.constantsToCompositum F M.E).toAlgebra
  refine ⟨{ toDiscreteSubfieldOver := M, FormField := SubfieldCompositum.compositum F M.E, incl := (SubfieldCompositum.compositum F M.E).subtype, compat := fun c => rfl,
            fg := SubfieldCompositum.compositum_fg F M.E h, ld := ?_, gen := ?_ }, rfl, Subfield.fieldRange_subtype _⟩
  · intro n f c hs hc
    exact SubfieldCompositum.exists_nontrivial_relation_with_coeffs_in_subfield F M.E h n (fun i => (f i : K)) (fun i => (f i).2) c hs hc
  · intro x
    obtain ⟨n, c, f, hx⟩ := F.gen x
    exact ⟨n, c, fun i => ⟨F.incl (f i), SubfieldCompositum.inclusion_mem_compositum F M.E _⟩, hx⟩

end Desingularization.SemistableReduction.LevelIdeals
