import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.LogChartCover
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.AdjoinForm
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.EtaleOverForm
import Desingularization.SemistableReduction.LevelModels.PolytopeMonoid.GordanLemma
open scoped NNReal BigOperators
namespace Desingularization.SemistableReduction.LevelIdeals
universe u

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {B : Subfield g.Eb} {K : Type u} [Field K] [Algebra g.Eb K]

theorem linearIndependent_of_linearIndependent_inclusion (L : FunctionFieldFormOver g B K) {ι : Type*} (F : ι → L.FormField) (hF : LinearIndependent g.Eb (fun i => L.incl (F i))) :
    LinearIndependent L.E F := by
  classical
  rw [linearIndependent_iff'] at hF ⊢
  intro s c hc i hi
  have h1 : ∑ j ∈ s, ((c j : L.E) : g.Eb) • L.incl (F j) = 0 := by
    rw [← map_zero L.incl, ← hc, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, L.compat]
  exact Subtype.ext (hF s _ h1 i hi)

theorem logMonomialsLinearIndependent_joinCoordinates_of_inclusion (L : FunctionFieldFormOver g B K) {r c d : ℕ} (e : Fin r → L.FormFieldˣ) (y : Fin c → L.FormField) (W : Fin d → L.FormField) (Q : Set (g.Eb × (Fin r → ℤ)))
    (Q' : Set (L.E × (Fin r → ℤ))) (h : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogMonomialsLinearIndependent (k := g.Eb) (inclUnits L e) Q (L.incl ∘ y) (L.incl ∘ W)) :
    Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogMonomialsLinearIndependent (k := L.E) e Q' (joinCoordinates y W) (Fin.elim0 : Fin 0 → L.FormField) := by
  let σ : (Fin (c + d) ⊕ Fin 0) ≃ (Fin c ⊕ Fin d) := (Equiv.sumEmpty _ _).trans finSumFinEquiv.symm
  have h0 : LinearIndependent L.E (fun t : (Fin r → ℤ) × ((Fin c ⊕ Fin d) →₀ ℕ) =>
      Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial e t.1 * t.2.prod fun i n => Sum.elim y W i ^ n) := by
    refine linearIndependent_of_linearIndependent_inclusion L _ ?_
    unfold Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogMonomialsLinearIndependent at h
    convert h using 2 with t
    rw [map_mul, inclusion_monomial, Finsupp.prod, Finsupp.prod, map_prod]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_pow]
    rcases i with i | i <;> rfl
  have h2 := h0.comp (fun t : (Fin r → ℤ) × ((Fin (c + d) ⊕ Fin 0) →₀ ℕ) => (t.1, Finsupp.equivMapDomain σ t.2))
    (fun a b hab => by
      simp only [Prod.mk.injEq] at hab
      exact Prod.ext hab.1 ((Finsupp.equivCongrLeft σ).injective hab.2))
  unfold Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogMonomialsLinearIndependent
  convert h2 using 2 with t
  simp only [Function.comp]
  congr 1
  rw [Finsupp.prod_equivMapDomain]
  refine Finset.prod_congr rfl fun i _ => ?_
  rcases i with i | i
  · simp [σ, joinCoordinates]
  · exact i.elim0

theorem isEtaleInclusion_of_eq {k : Type u} [Field k] {vk : Valuation k NNReal} {F : Type u} [Field F] [Algebra k F] {P P' A : Subalgebra vk.integer F}
    (heq : P = P') (h' : P' ≤ A) (hE : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.IsEtaleInclusion P' A h') : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.IsEtaleInclusion P A (heq ▸ h') := by
  subst heq
  exact hE

theorem isLogChartWith_restrictSubalgebra_and_image_spec (hSpec : ChartSpecDescends.{u}) (L : FunctionFieldForm g K) (π : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE K) (A : Subalgebra g.vE.integer K) {r c d m : ℕ}
    (t : Fin m → Fin r → g.Ebˣ) (hm : m = 0 → r = 0) (e : Fin r → L.FormFieldˣ) (y : Fin c → L.FormField) (W : Fin d → L.FormField) (a₀ : g.Eb × (Fin r → ℤ))
    (h : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.IsLogChart π A (inclUnits L e) (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid g.vE t) (L.incl ∘ y) (L.incl ∘ W) a₀) (hA : IsChartDefinedOverForm L A)
    (G : Finset (L.E × (Fin r → ℤ))) (hG1 : ∀ q ∈ G, (((q.1 : L.E) : g.Eb), q.2) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid g.vE t)
    (hG2 : ∀ T : Subalgebra g.vE.integer K, (∀ q ∈ G, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm (inclUnits L e) (((q.1 : L.E) : g.Eb), q.2) ∈ T) →
      ∀ q ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid g.vE t, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm (inclUnits L e) q ∈ T) :
    IsLogChartWith L (L.restrictSubalgebra A) t e (joinCoordinates y W) ∧ L.restrictSubalgebra '' Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec (L.restrictSubalgebra A) := by
  classical
  obtain ⟨hCh, -, ⟨hPA, hE⟩, hLI, -⟩ := h
  set Po := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.monoidTermAlgebra (vk := g.vE) (inclUnits L e) (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid g.vE t) (L.incl ∘ y) (L.incl ∘ W) with hPo
  set s : Finset L.FormField := G.image (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e) ∪ Finset.univ.image y ∪ Finset.univ.image W with hs
  have hPoeq : Po = Algebra.adjoin g.vE.integer (L.incl '' (s : Set L.FormField)) := by
    refine le_antisymm (Algebra.adjoin_le ?_) (Algebra.adjoin_le ?_)
    · rintro x ((⟨q, hq, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
      · exact hG2 _ (fun q' hq' => Algebra.subset_adjoin (show Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm (inclUnits L e) (((q'.1 : L.E) : g.Eb), q'.2) ∈ L.incl '' (s : Set L.FormField) from
          ⟨Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e q', Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hq'))), inclusion_monomialTerm_inclUnits L e q'⟩)) q hq
      · exact Algebra.subset_adjoin ⟨y i, by simp [hs], rfl⟩
      · exact Algebra.subset_adjoin ⟨W i, by simp [hs], rfl⟩
    · rintro x ⟨w, hw, rfl⟩
      simp only [hs, Finset.coe_union, Finset.coe_image, Set.mem_union, Set.mem_image, Finset.mem_coe, Finset.mem_univ, true_and] at hw
      rcases hw with (⟨q, hq, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩
      · rw [inclusion_monomialTerm_inclUnits]
        exact Algebra.subset_adjoin (Or.inl (Or.inl ⟨_, hG1 q hq, rfl⟩))
      · exact Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, rfl⟩))
      · exact Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)
  obtain ⟨hPoLev, hPoDn⟩ := adjoinHasForm kk g K L s
  rw [← hPoeq] at hPoLev hPoDn
  have hle1 : logChartAlgebra L t e (joinCoordinates y W) ≤ L.restrictSubalgebra Po := by
    refine Algebra.adjoin_le ?_
    rintro x ((⟨q, hq, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
    · show L.incl (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e q) ∈ Po
      rw [inclusion_monomialTerm_inclUnits]
      exact Algebra.subset_adjoin (Or.inl (Or.inl ⟨_, hq, rfl⟩))
    · show L.incl (Sum.elim y W (finSumFinEquiv.symm i)) ∈ Po
      rcases finSumFinEquiv.symm i with j | j
      · exact Algebra.subset_adjoin (Or.inl (Or.inr ⟨j, rfl⟩))
      · exact Algebra.subset_adjoin (Or.inr ⟨j, rfl⟩)
    · exact i.elim0
  have hle2 : L.restrictSubalgebra Po ≤ logChartAlgebra L t e (joinCoordinates y W) := by
    rw [hPoDn]
    refine Algebra.adjoin_le ?_
    intro w hw
    simp only [hs, Finset.coe_union, Finset.coe_image, Set.mem_union, Set.mem_image, Finset.mem_coe, Finset.mem_univ, true_and] at hw
    rcases hw with (⟨q, hq, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩
    · exact Algebra.subset_adjoin (Or.inl (Or.inl ⟨q, hG1 q hq, rfl⟩))
    · refine Algebra.subset_adjoin (Or.inl (Or.inr ⟨finSumFinEquiv (Sum.inl i), ?_⟩))
      simp [joinCoordinates]
    · refine Algebra.subset_adjoin (Or.inl (Or.inr ⟨finSumFinEquiv (Sum.inr i), ?_⟩))
      simp [joinCoordinates]
  have heq : logChartAlgebra L t e (joinCoordinates y W) = L.restrictSubalgebra Po := le_antisymm hle1 hle2
  have hdn : L.restrictSubalgebra Po ≤ L.restrictSubalgebra A := fun x hx => hPA hx
  have hEt := (etaleIffFormEtale kk g K L Po A hPA hdn hPoLev hA).1 hE
  obtain ⟨hChS, hsp⟩ := hSpec kk g g.E₀ K L A hCh hA
  refine ⟨⟨hChS, hm, ⟨heq ▸ hdn, ?_⟩, logMonomialsLinearIndependent_joinCoordinates_of_inclusion L e y W _ _ hLI⟩, hsp⟩
  exact isEtaleInclusion_of_eq heq hdn hEt
end

end Desingularization.SemistableReduction.LevelIdeals
