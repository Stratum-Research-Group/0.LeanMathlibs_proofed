import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.UnitFace
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.MonomialResidues
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization

variable {kk : Type u} [Field kk] {g : RankOneBase kk}
variable {K : Type u} [Field K] [Algebra g.Eb K] {L : FunctionFieldForm g K} {r s m : ℕ} {t : Fin m → Fin r → g.Ebˣ} {e : Fin r → L.FormFieldˣ} {z : Fin s → L.FormField}

theorem mem_monomialsAtPoint_of_uniformizer_pow_mem_span {R : Subalgebra L.valuation.integer L.FormField} {x : L.FormField} (hx : x ∈ R) (hx0 : x ≠ 0) (n : ℕ)
    (hn : L.uniformizerForm ^ n ∈ span R {x}) : x ∈ monomialsAtPoint L R := by
  refine ⟨hx, hx0, fun f hf => ?_⟩
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hf
  refine ⟨R.mul_mem a.2 (R.algebraMap_mem (⟨L.subfieldUniformizer, L.lt.le⟩ : L.valuation.integer)), n, ?_⟩
  rw [smul_pow]
  exact Submodule.smul_mem _ _ hn

theorem monomialTerm_mem_monomialsAtPoint {A' : Subalgebra L.valuation.integer L.FormField} (hPA : logChartAlgebra L t e z ≤ A') {q : L.E × (Fin r → ℤ)} (hq : q ∈ polytopeMonoidNonzero L.toDiscreteSubfieldOver t) :
    monomialTerm e q ∈ monomialsAtPoint L A' := by
  obtain ⟨n, hn⟩ := exists_pow_mul_inv_neg_mem_polytopeMonoid (t := t) hq.2
  refine mem_monomialsAtPoint_of_uniformizer_pow_mem_span (hPA (monomialTerm_mem_logChartAlgebra hq.1)) (Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.monomialTerm_ne_zero e hq.2) n
    (Submodule.mem_span_singleton.2 ⟨⟨_, hPA (monomialTerm_mem_logChartAlgebra (e := e) (z := z) hn)⟩, ?_⟩)
  show monomialTerm e (L.subfieldUniformizer ^ n * q.1⁻¹, -q.2) * monomialTerm e q = L.uniformizerForm ^ n
  rw [← Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.monomialTerm_mul]
  have : ((L.subfieldUniformizer ^ n * q.1⁻¹, -q.2) : L.E × (Fin r → ℤ)).1 * q.1 = L.subfieldUniformizer ^ n := by
    show L.subfieldUniformizer ^ n * q.1⁻¹ * q.1 = _
    rw [mul_assoc, inv_mul_cancel₀ hq.2, mul_one]
  rw [this]
  show monomialTerm e (L.subfieldUniformizer ^ n, -q.2 + q.2) = _
  rw [neg_add_cancel]
  simp [monomialTerm, FunctionFieldFormOver.uniformizerForm]

section
variable {ξ : Subalgebra L.valuation.integer L.FormField} {K' : Type u} [Field K'] [Algebra kk K'] {ρ : ξ →+* K'}

theorem mem_imageSubalgebra_iff (hρ : IsResidueMap L ξ ρ) {R : Subalgebra L.valuation.integer L.FormField} {y : K'} :
    y ∈ imageSubalgebra ρ R ↔ ∃ f : ξ, (f : L.FormField) ∈ R ∧ ρ f = y := by
  constructor
  · intro hy
    let S : Subalgebra kk K' :=
      { carrier := {y | ∃ f : ξ, (f : L.FormField) ∈ R ∧ ρ f = y}
        mul_mem' := by
          rintro _ _ ⟨f, hf, rfl⟩ ⟨f', hf', rfl⟩
          exact ⟨f * f', R.mul_mem hf hf', map_mul _ _ _⟩
        add_mem' := by
          rintro _ _ ⟨f, hf, rfl⟩ ⟨f', hf', rfl⟩
          exact ⟨f + f', R.add_mem hf hf', RingHom.map_add _ _ _⟩
        algebraMap_mem' := fun c => by
          obtain ⟨u, hu⟩ := exists_residueMap_levelIntegerToInteger_eq L.toDiscreteSubfieldOver c
          exact ⟨algebraMap L.valuation.integer ξ u, R.algebraMap_mem u, by rw [hρ.compat, hu]⟩ }
    exact (Algebra.adjoin_le (S := S) (fun y hy => hy) : imageSubalgebra ρ R ≤ S) hy
  · rintro ⟨f, hf, rfl⟩
    exact Algebra.subset_adjoin ⟨f, hf, rfl⟩

theorem imageSubalgebra_fg (hρ : IsResidueMap L ξ ρ) {R : Subalgebra L.valuation.integer L.FormField} (hRξ : R ≤ ξ) (hfg : R.FG) : (imageSubalgebra ρ R).FG := by
  classical
  obtain ⟨s0, hs⟩ := hfg
  let T : Set K' := {y | ∃ f : ξ, (f : L.FormField) ∈ (s0 : Set L.FormField) ∧ ρ f = y}
  have hT : T.Finite := by
    have : T ⊆ (fun x : L.FormField => if h : x ∈ ξ then ρ ⟨x, h⟩ else 0) '' (s0 : Set L.FormField) := by
      rintro _ ⟨f, hf, rfl⟩
      exact ⟨f, hf, by simp⟩
    exact (s0.finite_toSet.image _).subset this
  refine Subalgebra.fg_def.2 ⟨T, hT, le_antisymm ?_ ?_⟩
  · exact Algebra.adjoin_le fun y ⟨f, hf, hy⟩ => (mem_imageSubalgebra_iff hρ).2 ⟨f, hs ▸ Algebra.subset_adjoin hf, hy⟩
  · intro y hy
    obtain ⟨⟨f, hfξ⟩, hf, rfl⟩ := (mem_imageSubalgebra_iff hρ).1 hy
    change f ∈ R at hf
    clear hy
    rw [← hs] at hf
    induction hf using Algebra.adjoin_induction with
    | mem x hx => exact Algebra.subset_adjoin ⟨⟨x, hfξ⟩, hx, rfl⟩
    | algebraMap c =>
      rw [show (⟨algebraMap L.valuation.integer L.FormField c, hfξ⟩ : ξ) = algebraMap L.valuation.integer ξ c from rfl, hρ.compat]
      exact Subalgebra.algebraMap_mem _ _
    | add x y hx hy ihx ihy =>
      have hx' : x ∈ ξ := hRξ (hs ▸ hx)
      have hy' : y ∈ ξ := hRξ (hs ▸ hy)
      rw [show (⟨x + y, hfξ⟩ : ξ) = ⟨x, hx'⟩ + ⟨y, hy'⟩ from rfl, RingHom.map_add]
      exact Subalgebra.add_mem _ (ihx hx') (ihy hy')
    | mul x y hx hy ihx ihy =>
      have hx' : x ∈ ξ := hRξ (hs ▸ hx)
      have hy' : y ∈ ξ := hRξ (hs ▸ hy)
      rw [show (⟨x * y, hfξ⟩ : ξ) = ⟨x, hx'⟩ * ⟨y, hy'⟩ from rfl, map_mul]
      exact Subalgebra.mul_mem _ (ihx hx') (ihy hy')

theorem exists_eq_div_of_mem_imageSubalgebra (hρ : IsResidueMap L ξ ρ) {A' : Subalgebra L.valuation.integer L.FormField} (hloc : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsLocalizationOf A' ξ) (x : K') :
    ∃ a ∈ imageSubalgebra ρ A', ∃ b ∈ imageSubalgebra ρ A', b ≠ 0 ∧ x = a / b := by
  obtain ⟨f, rfl⟩ := hρ.surj x
  obtain ⟨a, ha, b, hb, hbU, hab⟩ := hloc.2 f f.2
  have haξ := hloc.1 ha
  have hbξ := hloc.1 hb
  have hb0 : ρ ⟨b, hbξ⟩ ≠ 0 := (ne_zero_iff_isUnitIn hρ _).2 hbU
  refine ⟨ρ ⟨a, haξ⟩, (mem_imageSubalgebra_iff hρ).2 ⟨_, ha, rfl⟩, ρ ⟨b, hbξ⟩, (mem_imageSubalgebra_iff hρ).2 ⟨_, hb, rfl⟩, hb0, ?_⟩
  rw [eq_div_iff hb0, ← map_mul]
  congr 1
  refine Subtype.ext ?_
  show (f : L.FormField) * b = a
  rw [hab, div_mul_cancel₀ _ hbU.2.1]
end

end Desingularization.SemistableReduction.LevelIdeals.MonomialResidues
