import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.UnitsInImageSubalgebra
import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.FaceIdeals.BoundaryComponentValuation
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolytopeMonoidSaturation.MonomialTerm
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.VerticalResolutionHypotheses

variable {kk : Type u} [Field kk] {g : RankOneBase kk}

theorem isDiscretelyValued_valuation (L : DiscreteSubfield g) : IsDiscretelyValued L.valuation := by
  refine ⟨L.subfieldUniformizer, fun h => L.ne (congrArg Subtype.val h), L.lt, fun c hc => ?_⟩
  obtain ⟨y, hy, hy1, e⟩ := L.unif c.1 c.2 hc
  have : c / L.subfieldUniformizer = ⟨y, hy⟩ := by
    rw [div_eq_iff (fun h => L.ne (congrArg Subtype.val h))]
    exact Subtype.ext (by rw [e]; exact mul_comm _ _)
  rw [this]; exact hy1

section
variable {L : DiscreteSubfield g} {r m : ℕ} {t : Fin m → Fin r → g.Ebˣ}

theorem polytopeMonoid_mul_mem {q q' : L.E × (Fin r → ℤ)} (hq : q ∈ polytopeMonoid L t) (hq' : q' ∈ polytopeMonoid L t) : (q.1 * q'.1, q.2 + q'.2) ∈ polytopeMonoid L t := by
  intro s
  have e : (((q.1 * q'.1 : L.E) : g.Eb)) * ((∏ i, t s i ^ (q.2 + q'.2) i : g.Ebˣ) : g.Eb) =
      ((q.1 : g.Eb) * ((∏ i, t s i ^ q.2 i : g.Ebˣ) : g.Eb)) * ((q'.1 : g.Eb) * ((∏ i, t s i ^ q'.2 i : g.Ebˣ) : g.Eb)) := by
    simp only [Pi.add_apply, zpow_add, Finset.prod_mul_distrib, Units.val_mul, Subfield.coe_mul]
    ring
  show g.vE _ ≤ 1
  rw [e, map_mul]
  exact mul_le_one' (hq s) (hq' s)

theorem polytopeMonoidNonzero_mul_mem {q q' : L.E × (Fin r → ℤ)} (hq : q ∈ polytopeMonoidNonzero L t) (hq' : q' ∈ polytopeMonoidNonzero L t) : (q.1 * q'.1, q.2 + q'.2) ∈ polytopeMonoidNonzero L t :=
  ⟨polytopeMonoid_mul_mem hq.1 hq'.1, mul_ne_zero hq.2 hq'.2⟩

theorem one_mem_polytopeMonoidNonzero : ((1 : L.E), (0 : Fin r → ℤ)) ∈ polytopeMonoidNonzero L t := by
  refine ⟨fun s => ?_, one_ne_zero⟩
  show g.vE _ ≤ 1
  simp

theorem exists_pow_uniformizer_mul_inv_mem_polytopeMonoid {q : L.E × (Fin r → ℤ)} (hq0 : q.1 ≠ 0) : ∃ n : ℕ, (L.subfieldUniformizer ^ n * q.1⁻¹, -q.2) ∈ polytopeMonoid L t := by
  have hpos : ∀ s, 0 < g.vE ((q.1 : g.Eb) * ((∏ i, t s i ^ q.2 i : g.Ebˣ) : g.Eb)) := fun s =>
    zero_lt_iff.2 ((map_ne_zero _).2 (mul_ne_zero (fun h => hq0 (Subtype.ext h)) (Units.ne_zero _)))
  choose N hN using fun s => exists_pow_lt_of_lt_one (hpos s) L.lt
  refine ⟨Finset.univ.sup N, fun s => ?_⟩
  have e : (((L.subfieldUniformizer ^ Finset.univ.sup N * q.1⁻¹ : L.E) : g.Eb)) * ((∏ i, t s i ^ (-q.2) i : g.Ebˣ) : g.Eb) =
      L.ϖ ^ Finset.univ.sup N * ((q.1 : g.Eb) * ((∏ i, t s i ^ q.2 i : g.Ebˣ) : g.Eb))⁻¹ := by
    simp only [Pi.neg_apply, zpow_neg, Finset.prod_inv_distrib, Units.val_inv_eq_inv_val, Subfield.coe_mul, SubmonoidClass.coe_pow, Subfield.coe_inv, mul_inv]
    rw [mul_assoc]; rfl
  show g.vE _ ≤ 1
  rw [e, map_mul, map_inv₀, map_pow]
  rw [← div_eq_mul_inv]
  refine div_le_one_of_le₀ ?_ zero_le
  exact (pow_le_pow_of_le_one zero_le L.lt.le (Finset.le_sup (Finset.mem_univ s))).trans (hN s).le
end

section
variable {K : Type u} [Field K] [Algebra g.Eb K] {L : FunctionFieldForm g K} {r s m : ℕ} {t : Fin m → Fin r → g.Ebˣ} {e : Fin r → L.FormFieldˣ} {z : Fin s → L.FormField}

theorem monomialTerm_mem_logChartAlgebra {q : L.E × (Fin r → ℤ)} (hq : q ∈ polytopeMonoid L.toDiscreteSubfieldOver t) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e q ∈ logChartAlgebra L t e z :=
  Algebra.subset_adjoin (Or.inl (Or.inl ⟨q, hq, rfl⟩))

theorem monomialTerm_mem_monomialsAtPoint {q : L.E × (Fin r → ℤ)} (hq : q ∈ polytopeMonoidNonzero L.toDiscreteSubfieldOver t) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e q ∈ monomialsAtPoint L (logChartAlgebra L t e z) := by
  obtain ⟨n, hn⟩ := exists_pow_uniformizer_mul_inv_mem_polytopeMonoid (t := t) hq.2
  refine mem_monomialsAtPoint_iff.2 ⟨monomialTerm_mem_logChartAlgebra hq.1, Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.monomialTerm_ne_zero e hq.2, n, Submodule.mem_span_singleton.2 ⟨⟨_, monomialTerm_mem_logChartAlgebra (e := e) (z := z) hn⟩, ?_⟩⟩
  show Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e (L.subfieldUniformizer ^ n * q.1⁻¹, -q.2) * Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e q = L.uniformizerForm ^ n
  rw [← Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.monomialTerm_mul]
  have : ((L.subfieldUniformizer ^ n * q.1⁻¹, -q.2) : L.E × (Fin r → ℤ)).1 * q.1 = L.subfieldUniformizer ^ n := by
    show L.subfieldUniformizer ^ n * q.1⁻¹ * q.1 = _
    rw [mul_assoc, inv_mul_cancel₀ hq.2, mul_one]
  rw [this]
  show Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e (L.subfieldUniformizer ^ n, -q.2 + q.2) = _
  rw [neg_add_cancel]
  simp [Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm, FunctionFieldFormOver.uniformizerForm]

theorem isMonomialAt_of_eq_span {J : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField} {R : Subalgebra L.valuation.integer L.FormField} {T : Set L.FormField} (hJ : J R = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R T)
    (hT : T ⊆ monomialsAtPoint L R) : IsMonomialAt L J R := by
  have hTJ : T ⊆ J R := by rw [hJ]; exact Submodule.subset_span
  show J R = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R (J R ∩ monomialsAtPoint L R)
  apply Set.Subset.antisymm
  · intro f hf
    rw [hJ] at hf
    exact Submodule.span_mono (fun x hx => Set.mem_inter (hTJ hx) (hT hx)) hf
  · intro f hf
    have h1 : f ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R (J R) := Submodule.span_mono Set.inter_subset_left hf
    rw [hJ] at h1 ⊢
    unfold Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span at h1 ⊢
    rwa [Submodule.span_eq] at h1

end

end Desingularization.SemistableReduction.LevelIdeals.VerticalResolutionHypotheses
