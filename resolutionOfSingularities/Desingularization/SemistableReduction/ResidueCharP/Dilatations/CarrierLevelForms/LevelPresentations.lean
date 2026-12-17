import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.EtaleLevelForms
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.VerticalDilatation
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.LevelIdeals

variable {kk : Type u} [Field kk] {g : RankOneBase kk}

def HasLevelPresentations (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (L : FunctionFieldForm g A.K) : Prop :=
  ∀ m ∈ A.c.M, ∀ i, ∃ p' : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LocalPresentation L.valuation L.FormField, IsRestrictedPresentation L (m.p i) p' ∧ p'.IsAlgebraicOn (L.restrictSubalgebra (m.A i))

theorem carriersHaveLevelForms_of_hasLevelPresentations {A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE} {L : FunctionFieldForm g A.K} (h : HasLevelPresentations A L) : CarriersHaveLevelForms A L := by
  intro m hm i
  obtain ⟨p', ⟨hN, hT, hε, hτ⟩, hA⟩ := h m hm i
  refine ⟨p', ⟨hN, hT, hε, fun f d => ?_⟩, hA⟩
  rw [hτ f d, Finsupp.equivMapDomain_eq_mapDomain]
  rfl

namespace LevelSubalgebra
variable {K : Type u} [Field K] [Algebra g.Eb K]

theorem isAlgebraicOn_restrictSubalgebra_of_isRestrictedPresentation (hS : IntegersSplitOverLevelIntegers.{u}) (hLD : LinearIndepOverFieldFormOfLevelField.{u}) (L : FunctionFieldForm g K) (p : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LocalPresentation g.vE K) (p' : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LocalPresentation L.valuation L.FormField)
    (hd : IsRestrictedPresentation L p p') (A : Subalgebra g.vE.integer K) (hch : IsChartDefinedOverForm L A)
    (B : Subalgebra g.vE.integer (MvPowerSeries (Fin p.N) K)) (hcar : IsCarrierDefinedOverForm L B)
    (s t : MvPolynomial (Fin p.N) A →+* B) (hTA : p.T ∈ A) (hB : ∀ b ∈ B, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.HasCoeffsIn (A : Set K) b)
    (hsX : ∀ i, (s (MvPolynomial.X i) : MvPowerSeries (Fin p.N) K) = X i) (htX : ∀ i, (t (MvPolynomial.X i) : MvPowerSeries (Fin p.N) K) = X i)
    (hsC : ∀ a : A, (s (MvPolynomial.C a) : MvPowerSeries (Fin p.N) K) = C (a : K))
    (htC : ∀ a : A, (t (MvPolynomial.C a) : MvPowerSeries (Fin p.N) K) = p.τ a) (hs : s.Etale) (ht : t.Etale)
    (hres : ∀ q : Ideal B, q.IsPrime → (∀ b : B, (b : MvPowerSeries (Fin p.N) K) = C p.T → b ∈ q) → ∀ b : B,
      (∃ n d, s d ∉ q ∧ s d * b - s n ∈ q) ∧ (∃ n d, t d ∉ q ∧ t d * b - t n ∈ q))
    (hvert : ∀ q : Ideal B, q.IsPrime → (∀ b : B, (b : MvPowerSeries (Fin p.N) K) = C p.T → b ∈ q) →
      ∀ (c : g.Eb) (b : B), g.vE c < 1 → (b : MvPowerSeries (Fin p.N) K) = C (algebraMap g.Eb K c) → b ∈ q) :
    p'.IsAlgebraicOn (L.restrictSubalgebra A) := by
  obtain ⟨h, hT, -, hτ⟩ := hd
  rcases p' with ⟨N', τ', id0', T', ε', fixT', lev'⟩
  dsimp only at h hT hτ
  subst h
  have hτ' : ∀ y, powerSeriesMap L (τ' y) = p.τ (L.incl y) := by
    intro y
    ext d
    rw [coeff_map, hτ y d]
    congr 2
    ext a
    rfl
  exact exists_levelForm_of_etale_structureMaps hS hLD L p.τ τ'.toRingHom hτ' id0' p.T T' hT A hch B hcar s t hTA hB hsX htX hsC htC hs ht hres hvert

end LevelSubalgebra

theorem exists_isPresentationOverForm_chain (hBr : FieldFormRangeIffIsLevel.{u}) (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) :
    ∃ L₀ : FunctionFieldForm g A.K, IsPresentationOverForm L₀ A.c.tor ∧ ∀ m ∈ A.c.M, ∀ i, IsPresentationOverForm L₀ (m.p i) := by
  obtain ⟨K₀, hK₀, htor, hM, -⟩ := A.c.lev
  obtain ⟨L₀, rfl⟩ := (hBr kk g A.K).2 K₀ hK₀
  refine ⟨L₀, ⟨fun y d => RingHom.mem_fieldRange.1 (htor _ (RingHom.mem_fieldRange.2 ⟨y, rfl⟩) d), ?_⟩, fun m hm i =>
    ⟨fun y d => RingHom.mem_fieldRange.1 ((hM m hm i).2 _ (RingHom.mem_fieldRange.2 ⟨y, rfl⟩) d),
      RingHom.mem_fieldRange.1 (hM m hm i).1⟩⟩
  rw [A.c.isTor.1]
  exact ⟨1, map_one _⟩

theorem eventuallyLarge_forall_families (hdir : FieldFormsDirected.{u}) (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (L₀ : FunctionFieldForm g A.K)
    {P : ∀ m : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.PresentationFamily A.F.X, m.ι → FunctionFieldForm g A.K → Prop} (h : ∀ m ∈ A.c.M, ∀ i, EventuallyLarge (P m i)) :
    EventuallyLarge fun L : FunctionFieldForm g A.K => ∀ m ∈ A.c.M, ∀ i, P m i L := by
  have hd := (hdir kk g A.K).1
  refine EventuallyLarge.forall_of_finite ⟨L₀⟩ hd (s := {m | m ∈ A.c.M}) (List.finite_toSet A.c.M) (P := fun m L => ∀ i, P m i L) fun m hm => ?_
  have := m.fin
  obtain ⟨L, hL⟩ := EventuallyLarge.forall_of_finite ⟨L₀⟩ hd (s := (Set.univ : Set m.ι)) Set.finite_univ (P := fun i L => P m i L) fun i _ => h m hm i
  exact ⟨L, fun L' hL' i => hL L' hL' i trivial⟩

theorem eventuallyLarge_hasLevelPresentations (hdir : FieldFormsDirected.{u}) (hBr : FieldFormRangeIffIsLevel.{u}) (h0 : HasFormMonotone.{u}) (h1 : AdjoinHasForm.{u}) (h7 : PresentationOverFormMonotone.{u}) (hCarrierExtends : EtaleCarrierEventuallyDefinedOverForm.{u})
    (hS : IntegersSplitOverLevelIntegers.{u}) (hLD : LinearIndepOverFieldFormOfLevelField.{u}) (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) : EventuallyLarge fun L : FunctionFieldForm g A.K => HasLevelPresentations A L := by
  obtain ⟨L₀, -, hL₀⟩ := exists_isPresentationOverForm_chain hBr A
  refine eventuallyLarge_forall_families hdir A L₀ (P := fun m i L => ∃ p' : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LocalPresentation L.valuation L.FormField, IsRestrictedPresentation L (m.p i) p' ∧ p'.IsAlgebraicOn (L.restrictSubalgebra (m.A i)))
    fun m hm i => ?_
  obtain ⟨hchart, hsub, ⟨hTA, B, s, t, hB, hsX, htX, hsC, htC, hs, ht, hres⟩, -⟩ := m.chart i
  obtain ⟨L₁, h01, hch, -⟩ := ChartDefinedOverForm.exists_ge_isChartDefinedOverForm_and_mem_range hdir h1 L₀ (m.A i) hchart.1 0
  obtain ⟨L₂, h12, hcar⟩ := hCarrierExtends kk g A.K L₁ (m.A i) (m.p i).N B s hchart.1 hB hsX hsC hs
  refine ⟨L₂, fun L hL => ?_⟩
  have hPL : IsPresentationOverForm L (m.p i) := (h7 kk g A.K L₀ (m.p i) (hL₀ m hm i)).1 L (h01.trans (h12.trans hL))
  obtain ⟨p', hp'⟩ := (h7 kk g A.K L (m.p i) hPL).2
  have hϖ : ((g.vE A.F.ϖ : ℝ≥0) : ℝ) = Real.exp (-1) := A.F.nrm
  have hϖ0 : A.F.ϖ ≠ 0 := by
    intro h
    rw [h, map_zero] at hϖ
    exact (Real.exp_pos (-1)).ne hϖ
  have hϖ1 : g.vE A.F.ϖ ≤ 1 := by
    have : ((g.vE A.F.ϖ : ℝ≥0) : ℝ) ≤ 1 := by rw [hϖ]; exact Real.exp_le_one_iff.mpr (by norm_num)
    exact_mod_cast this
  refine ⟨p', hp', LevelSubalgebra.isAlgebraicOn_restrictSubalgebra_of_isRestrictedPresentation hS hLD L (m.p i) p' hp' (m.A i) ((h0 kk g A.K L₁ L (h12.trans hL)).1 _ hch) B (hcar L hL)
    s t hTA hB hsX htX hsC htC hs ht hres fun q hq hqT => ?_⟩
  refine LevelSubalgebra.mem_of_valuation_lt_one_of_radius_mem (m.A i) B s hsC (m.p i).T hTA A.F.ϖ hϖ0 hϖ1 (fun R hR => ?_) q hq hqT
  have hRX : R ∈ A.F.X := hsub hR
  have hmem : algebraMap g.Eb A.K A.F.ϖ ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.pullback A.F.X A.F.π R :=
    Submodule.subset_span ⟨R, hRX, ⟨le_rfl, subset_rfl⟩, by rw [A.F.const R hRX]; exact Submodule.subset_span rfl⟩
  exact ((A.c.rad m hm i R hR).2.2 hmem).2

theorem eventuallyCarriersHaveLevelForms_of_directed (hdir : FieldFormsDirected.{u}) (hBr : FieldFormRangeIffIsLevel.{u}) (h0 : HasFormMonotone.{u}) (h1 : AdjoinHasForm.{u}) (h7 : PresentationOverFormMonotone.{u}) (hCarrierExtends : EtaleCarrierEventuallyDefinedOverForm.{u})
    (hS : IntegersSplitOverLevelIntegers.{u}) (hLD : LinearIndepOverFieldFormOfLevelField.{u}) (g : RankOneBase kk) : EventuallyCarriersHaveLevelForms g := fun A => by
  obtain ⟨L, hL⟩ := eventuallyLarge_hasLevelPresentations hdir hBr h0 h1 h7 hCarrierExtends hS hLD A
  exact ⟨L, fun L' h => carriersHaveLevelForms_of_hasLevelPresentations (hL L' h)⟩

end Desingularization.SemistableReduction.LevelIdeals
