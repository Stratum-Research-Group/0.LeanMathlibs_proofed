import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.EtaleCutChart
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FieldFormConsequences
namespace Desingularization.SemistableReduction.LevelIdeals
universe u

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem mem_of_mem_span_of_subset_formField (L : FunctionFieldForm g K) {R : Subalgebra L.valuation.integer L.FormField} {T : Set L.FormField} (hT : T ⊆ R) {x : L.FormField}
    (hx : x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R T) : x ∈ R := by
  induction hx using Submodule.span_induction with
  | mem x hx => exact hT hx
  | zero => exact R.zero_mem
  | add x y _ _ hx hy => exact R.add_mem hx hy
  | smul a x _ hx => rw [Subalgebra.smul_def, smul_eq_mul]; exact R.mul_mem a.2 hx

theorem closureIdeal_restrictSubalgebra_eq_span (L : FunctionFieldForm g K) (A₃ : Subalgebra g.vE.integer K) (hA : IsChartDefinedOverForm L A₃) (ξ : Subalgebra g.vE.integer K) (hlξ : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsLocalSubalgebra ξ)
    {c c' : ℕ} (yw : Fin c' → L.FormField) (b : Fin c ↪ Fin c')
    (hcl : ∀ R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A₃, Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.closureIdeal ξ R = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R (Set.range fun l => L.incl (yw (b l))))
    (hyN : ∀ l, L.incl (yw (b l)) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn ξ) (hyA : ∀ l, yw (b l) ∈ L.restrictSubalgebra A₃)
    (R : Subalgebra g.vE.integer K) (hsp : L.restrictSubalgebra R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec (L.restrictSubalgebra A₃)) (hle : L.restrictSubalgebra R ≤ L.restrictSubalgebra ξ) :
    Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.closureIdeal (L.restrictSubalgebra ξ) (L.restrictSubalgebra R) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span (L.restrictSubalgebra R) (Set.range fun l => yw (b l)) := by
  have hB := NormalizedBlowupCharts.specLocalization_rankOneBase g
  obtain ⟨-, hA'R, hfr⟩ := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.mem_spec_iff.1 hsp
  ext f
  constructor
  · rintro ⟨hfR, hfξ⟩
    have hfN := hfξ hle
    obtain ⟨a, ha, s, hs, hsU, rfl⟩ := hfr f hfR
    have haN : a ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn (L.restrictSubalgebra ξ) := by
      have := FormSpace.mul_mem_nonunitsIn (L.restrictSubalgebra ξ) (hle (hA'R hs)) hfN
      rwa [mul_div_cancel₀ _ hsU.2.1] at this
    have hao : L.incl a ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span A₃ (Set.range fun l => L.incl (yw (b l))) := by
      refine hB.span_local.2 fun R' hR' => ?_
      rw [← hcl R' hR']
      exact ⟨Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IdealSheaves.le_of_mem_spec hB hR' ha, fun _ => (FormSpace.mem_nonunitsIn_restrictSubalgebra_iff L ξ a).1 haN⟩
    have hI : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span (L.restrictSubalgebra A₃) (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span (L.restrictSubalgebra A₃) (Set.range fun l => yw (b l))) =
        Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span (L.restrictSubalgebra A₃) (Set.range fun l => yw (b l)) := by
      unfold Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span; rw [Submodule.span_span]
    have hff := formOfExtendedSubmoduleEq kk g K L A₃ (Or.inl hA) _ hI
    have haI : a ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span (L.restrictSubalgebra A₃) (Set.range fun l => yw (b l)) := by
      rw [← hff]
      show L.incl a ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span A₃ (L.incl '' Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span (L.restrictSubalgebra A₃) (Set.range fun l => yw (b l)))
      refine Submodule.span_mono ?_ hao
      rintro _ ⟨l, rfl⟩
      exact ⟨yw (b l), Submodule.subset_span ⟨l, rfl⟩, rfl⟩
    have := Submodule.smul_mem _ (⟨s⁻¹, hsU.2.2⟩ : L.restrictSubalgebra R) (FormSpace.mem_span_of_le_of_mem_span hA'R _ haI)
    rw [Subalgebra.smul_def, smul_eq_mul] at this
    rw [div_eq_inv_mul]; exact this
  · intro hf
    refine ⟨mem_of_mem_span_of_subset_formField L (by rintro _ ⟨l, rfl⟩; exact hA'R (hyA l)) hf, fun _ => ?_⟩
    rw [FormSpace.mem_nonunitsIn_restrictSubalgebra_iff]
    have h1 := FormSpace.inclusion_mem_span_image L (fun x hx => hle hx) hf
    rw [← Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.span_nonunitsIn hlξ]
    refine Submodule.span_mono ?_ h1
    rintro _ ⟨_, ⟨l, rfl⟩, rfl⟩
    exact hyN l

end
end Desingularization.SemistableReduction.LevelIdeals
