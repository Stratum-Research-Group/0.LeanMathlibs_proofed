import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.PolytopeAlgebra
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.LevelFormsOfIdeals
import Desingularization.SemistableReduction.ResidueCharP.ChartFormDescent.SemistableChartForm
open scoped NNReal BigOperators
namespace Desingularization.SemistableReduction.LevelIdeals
universe u

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {B : Subfield g.Eb} {K : Type u} [Field K] [Algebra g.Eb K]

def IsEtaleLogChartCover (π : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE K) (V : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K) : Prop :=
  ∃ s : Set (Subalgebra g.vE.integer K), s.Finite ∧
    (∀ A ∈ s, ∃ (r c d : ℕ) (e : Fin r → Kˣ) (Q : Set (g.Eb × (Fin r → ℤ))) (y : Fin c → K) (W : Fin d → K) (a₀ : g.Eb × (Fin r → ℤ)),
      Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.IsLogChart π A e Q y W a₀) ∧ V = ⋃ A ∈ s, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A

def LevelContains (L : FunctionFieldFormOver g B K) (sE : Finset g.Eb) (sK : Finset K) : Prop := (∀ c ∈ sE, c ∈ L.E) ∧ ∀ x ∈ sK, x ∈ Set.range L.incl

def joinCoordinates {F : Type u} {c d : ℕ} (y : Fin c → F) (W : Fin d → F) (i : Fin (c + d)) : F := Sum.elim y W (finSumFinEquiv.symm i)
end

variable {kk : Type u} [Field kk]

def LevelFormOfEtaleLogChartIsLogChart (g : RankOneBase kk) : Prop :=
  ∀ (K : Type u) [Field K] [Algebra g.Eb K] (π : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE K) (A : Subalgebra g.vE.integer K) (r c d : ℕ) (e : Fin r → Kˣ)
    (Q : Set (g.Eb × (Fin r → ℤ))) (y : Fin c → K) (W : Fin d → K) (a₀ : g.Eb × (Fin r → ℤ)), Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.IsLogChart π A e Q y W a₀ →
    ∃ (sE : Finset g.Eb) (sK : Finset K), ∀ L : FunctionFieldForm g K, LevelContains L sE sK →
      IsLogChart L (L.restrictSubalgebra A) ∧ L.restrictSubalgebra '' Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec (L.restrictSubalgebra A)

def LevelFormLogChartedOfLogChartCover (g : RankOneBase kk) : Prop :=
  ∀ (K : Type u) [Field K] [Algebra g.Eb K] (π : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE K) (V : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K), IsEtaleLogChartCover π V →
    ∃ (sE : Finset g.Eb) (sK : Finset K), ∀ L : FunctionFieldForm g K, LevelContains L sE sK → ∀ S ∈ L.formSpace V, IsLogChartPoint L (L.formSpace V) S

def LogChartCoverOfGoodCharts (g : RankOneBase kk) : Prop :=
  ∀ (K : Type u) [Field K] [Algebra g.Eb K] (π : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE K) (V : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K),
    (∃ s : Set (Subalgebra g.vE.integer K), s.Finite ∧ (∀ A ∈ s, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart A ∧ ∃ T : Set K, T.Finite ∧ Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsGeneratedOn A π T) ∧
      V = ⋃ A ∈ s, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A) → (∀ R ∈ V, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.HasLogCoordinates π R) → IsEtaleLogChartCover π V

def LevelFormLogChartedOfGoodCharts (g : RankOneBase kk) : Prop :=
  ∀ (K : Type u) [Field K] [Algebra g.Eb K] (π : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE K) (V : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K),
    (∃ s : Set (Subalgebra g.vE.integer K), s.Finite ∧ (∀ A ∈ s, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart A ∧ ∃ T : Set K, T.Finite ∧ Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsGeneratedOn A π T) ∧
      V = ⋃ A ∈ s, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A) → (∀ R ∈ V, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.HasLogCoordinates π R) → Nonempty (FunctionFieldForm g K) →
    EventuallyLarge fun L : FunctionFieldForm g K => ∀ S ∈ L.formSpace V, IsLogChartPoint L (L.formSpace V) S

theorem LevelContains.mono {g : RankOneBase kk} {B : Subfield g.Eb} {K : Type u} [Field K] [Algebra g.Eb K] {L : FunctionFieldFormOver g B K} {sE sE' : Finset g.Eb} {sK sK' : Finset K}
    (h : LevelContains L sE' sK') (hE : sE ⊆ sE') (hK : sK ⊆ sK') : LevelContains L sE sK :=
  ⟨fun c hc => h.1 c (hE hc), fun x hx => h.2 x (hK hx)⟩

theorem levelFormLogChartedOfCover_of_etaleLogChart (g : RankOneBase kk) (h : LevelFormOfEtaleLogChartIsLogChart g) : LevelFormLogChartedOfLogChartCover g := by
  classical
  rintro K _ _ π V ⟨s, hs, hch, rfl⟩
  have h1 : ∀ A ∈ s, ∃ (sE : Finset g.Eb) (sK : Finset K), ∀ L : FunctionFieldForm g K, LevelContains L sE sK →
      IsLogChart L (L.restrictSubalgebra A) ∧ L.restrictSubalgebra '' Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec (L.restrictSubalgebra A) := by
    intro A hA
    obtain ⟨r, c, d, e, Q, y, W, a₀, hL⟩ := hch A hA
    exact h K π A r c d e Q y W a₀ hL
  choose! fE fK hf using h1
  refine ⟨hs.toFinset.biUnion fE, hs.toFinset.biUnion fK, fun L hL S hS => ?_⟩
  obtain ⟨R, hR, rfl⟩ := hS
  simp only [Set.mem_iUnion] at hR
  obtain ⟨A, hA, hRA⟩ := hR
  obtain ⟨hlg, hsp⟩ := hf A hA L (hL.mono (Finset.subset_biUnion_of_mem fE (hs.mem_toFinset.2 hA)) (Finset.subset_biUnion_of_mem fK (hs.mem_toFinset.2 hA)))
  refine ⟨L.restrictSubalgebra A, hlg, hsp ▸ ⟨R, hRA, rfl⟩, ?_⟩
  rw [← hsp]
  rintro _ ⟨R', hR', rfl⟩
  exact ⟨R', Set.mem_iUnion₂.2 ⟨A, hA, hR'⟩, rfl⟩

theorem eventuallyLarge_levelContains (hd : FieldFormsDirected.{u}) (g : RankOneBase kk) (K : Type u) [Field K] [Algebra g.Eb K] (hn : Nonempty (FunctionFieldForm g K)) (sE : Finset g.Eb) (sK : Finset K) :
    EventuallyLarge fun L : FunctionFieldForm g K => LevelContains L sE sK := by
  classical
  obtain ⟨hdir, hK, hE⟩ := hd kk g K
  have h1 : EventuallyLarge fun L : FunctionFieldForm g K => ∀ c ∈ (sE : Set g.Eb), c ∈ L.E :=
    EventuallyLarge.forall_of_finite hn hdir sE.finite_toSet fun c _ => by
      obtain ⟨L', -, hc⟩ := hE hn.some c
      exact ⟨L', fun L hL => hL.1 hc⟩
  have h2 : EventuallyLarge fun L : FunctionFieldForm g K => ∀ x ∈ (sK : Set K), x ∈ Set.range L.incl :=
    EventuallyLarge.forall_of_finite hn hdir sK.finite_toSet fun x _ => by
      obtain ⟨L', -, y, hy⟩ := hK hn.some x
      exact ⟨L', fun L hL => hL.2 ⟨y, hy⟩⟩
  exact EventuallyLarge.and hdir h1 h2

theorem levelFormLogChartedOfGoodCharts_of_cover (hd : FieldFormsDirected.{u}) (g : RankOneBase kk) (h1 : LevelFormLogChartedOfLogChartCover g) (h2 : LogChartCoverOfGoodCharts g) : LevelFormLogChartedOfGoodCharts g := by
  intro K _ _ π V hV hG hn
  obtain ⟨sE, sK, h⟩ := h1 K π V (h2 K π V hV hG)
  obtain ⟨L₀, hL₀⟩ := eventuallyLarge_levelContains hd g K hn sE sK
  exact ⟨L₀, fun L hL => h L (hL₀ L hL)⟩

end Desingularization.SemistableReduction.LevelIdeals
