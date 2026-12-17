import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.MonomialResidueCoordinates
universe u
namespace Desingularization.SemistableReduction.LevelIdeals.Dilatation

variable {kk : Type u} [Field kk] {g : RankOneBase kk}

def HIdealDivMemBelow (g : RankOneBase kk) : Prop :=
  ∀ (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (L : FunctionFieldForm g A.K) (𝔰 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField) (G Y : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace L.valuation L.FormField) (ξ : Subalgebra L.valuation.integer L.FormField)
    (φ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField), VerticalSetting A L 𝔰 G Y ξ φ → ∀ x ∈ monomialsAtPoint L ξ, ∀ R ∈ Y, R ≤ ξ → ∀ H ∈ monomialMultipleIdeal L ξ x R, H / x ∈ ξ

section
variable {F : Type u} [Field F] [Algebra kk F]

theorem span_spanIn {R T : Subalgebra kk F} (hle : R ≤ T) (S : Set F) :
    Submodule.span T (Desingularization.LogRegularModels.spanIn R S) = Submodule.span T S := by
  refine le_antisymm (Submodule.span_le.2 fun w hw => ?_) (Submodule.span_mono Submodule.subset_span)
  induction hw using Submodule.span_induction with
  | mem w hw => exact Submodule.subset_span hw
  | zero => exact Submodule.zero_mem _
  | add a b _ _ ha hb => exact Submodule.add_mem _ ha hb
  | smul r w _ hw => exact Submodule.smul_mem _ (⟨(r : F), hle r.2⟩ : T) hw

theorem span_mulIdeal {R T : Subalgebra kk F} (hle : R ≤ T) (I J : Desingularization.LogRegularModels.IdealSheaf kk F) :
    Submodule.span T (Desingularization.SemistableReduction.BallPresentations.mulIdeal I J R) = Submodule.span T (I R) * Submodule.span T (J R) := by
  rw [Desingularization.SemistableReduction.BallPresentations.mulIdeal, span_spanIn hle, Submodule.span_mul_span]
  congr 1
  ext f
  simp only [Set.mem_setOf_eq, Set.mem_mul]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨a, ha, b, hb, rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨a, ha, b, hb, rfl⟩

theorem exists_span_eq_singleton_of_span_foldr_mulIdeal {α : Type u} [Desingularization.PerfectBaseField kk] {R T : Subalgebra kk F} (hle : R ≤ T) (hT : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra T) (f : α → Desingularization.LogRegularModels.IdealSheaf kk F) :
    ∀ (l : List α) (g₀ : F), g₀ ≠ 0 → Submodule.span T ((l.map f).foldr Desingularization.SemistableReduction.BallPresentations.mulIdeal Desingularization.SemistableReduction.BirationalAlgebra.oneIdeal R) = Submodule.span T {g₀} →
      ∀ y ∈ l, ∃ c : F, c ≠ 0 ∧ Submodule.span T (f y R) = Submodule.span T {c} := by
  intro l
  induction l with
  | nil => intro _ _ _ y hy; simp at hy
  | cons y0 l ih =>
    intro g₀ hg h y hy
    rw [List.map_cons, List.foldr_cons, span_mulIdeal hle] at h
    obtain ⟨a, ha, hA⟩ := (Desingularization.SemistableReduction.LevelIdeals.ChartAxioms.subalgebraSpectrumProperties kk).princ_factor hT hg h
    rw [mul_comm] at h
    obtain ⟨b, hb, hB⟩ := (Desingularization.SemistableReduction.LevelIdeals.ChartAxioms.subalgebraSpectrumProperties kk).princ_factor hT hg h
    rcases List.mem_cons.1 hy with rfl | hy
    · exact ⟨a, ha, hA⟩
    · exact ih b hb hB y hy
end

section
variable {X : DilatationContext g}

def residuePreimage (hρ : IsResidueMap X.L X.ξ X.ρ) (T : Subalgebra kk X.K') : Subalgebra X.L.valuation.integer X.L.FormField where
  carrier := {f | ∃ h : f ∈ X.ξ, X.ρ ⟨f, h⟩ ∈ T}
  mul_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    exact ⟨mul_mem ha hb, by rw [show (⟨a * b, mul_mem ha hb⟩ : X.ξ) = ⟨a, ha⟩ * ⟨b, hb⟩ from rfl, map_mul]; exact mul_mem ha' hb'⟩
  add_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    exact ⟨add_mem ha hb, by rw [show (⟨a + b, add_mem ha hb⟩ : X.ξ) = ⟨a, ha⟩ + ⟨b, hb⟩ from rfl, RingHom.map_add]; exact add_mem ha' hb'⟩
  algebraMap_mem' := fun c => ⟨Subalgebra.algebraMap_mem _ c, by
    show X.ρ (algebraMap _ X.ξ c) ∈ T
    rw [hρ.compat c]; exact T.algebraMap_mem _⟩

theorem mem_residuePreimage_iff (hρ : IsResidueMap X.L X.ξ X.ρ) {T : Subalgebra kk X.K'} {f : X.L.FormField} : f ∈ residuePreimage hρ T ↔ ∃ z ∈ T, X.IsLiftOf f z :=
  ⟨fun ⟨h, h'⟩ => ⟨_, h', h, rfl⟩, fun ⟨z, hz, h, e⟩ => ⟨h, e ▸ hz⟩⟩

theorem isUnitIn_residuePreimage_of_isLiftOf (hρ : IsResidueMap X.L X.ξ X.ρ) {T : Subalgebra kk X.K'} {f : X.L.FormField} {z : X.K'} (hl : X.IsLiftOf f z) (hz : Desingularization.LogRegularModels.IsUnitIn T z) :
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn (residuePreimage hρ T) f := by
  have hu := isUnitIn_of_lift_ne_zero hρ hl hz.2.1
  exact ⟨(mem_residuePreimage_iff hρ).2 ⟨z, hz.1, hl⟩, hu.2.1, (mem_residuePreimage_iff hρ).2 ⟨z⁻¹, hz.2.2, lift_inv hρ hl hz.2.1⟩⟩

theorem exists_isLiftOf_isUnitIn_of_isUnitIn_residuePreimage (hρ : IsResidueMap X.L X.ξ X.ρ) {T : Subalgebra kk X.K'} {f : X.L.FormField} (hu : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn (residuePreimage hρ T) f) :
    ∃ z, X.IsLiftOf f z ∧ Desingularization.LogRegularModels.IsUnitIn T z := by
  obtain ⟨z, hz, hl⟩ := (mem_residuePreimage_iff hρ).1 hu.1
  obtain ⟨z', hz', hl'⟩ := (mem_residuePreimage_iff hρ).1 hu.2.2
  have h1 := lift_mul hl hl'
  rw [mul_inv_cancel₀ hu.2.1] at h1
  have h2 : z * z' = 1 := lift_unique h1 lift_one
  have hz0 : z ≠ 0 := left_ne_zero_of_mul_eq_one h2
  refine ⟨z, hl, hz, hz0, ?_⟩
  rw [inv_eq_of_mul_eq_one_right h2]; exact hz'

theorem isLocalSubalgebra_residuePreimage [Desingularization.PerfectBaseField kk] (hρ : IsResidueMap X.L X.ξ X.ρ) {T : Subalgebra kk X.K'} (hT : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra T) : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsLocalSubalgebra (residuePreimage hρ T) := by
  intro f hf
  obtain ⟨z, hz, hl⟩ := (mem_residuePreimage_iff hρ).1 hf
  rcases hT z hz with h | h
  · exact Or.inl (isUnitIn_residuePreimage_of_isLiftOf hρ hl h)
  · exact Or.inr (isUnitIn_residuePreimage_of_isLiftOf hρ (lift_sub lift_one hl) h)

end

end Desingularization.SemistableReduction.LevelIdeals.Dilatation
