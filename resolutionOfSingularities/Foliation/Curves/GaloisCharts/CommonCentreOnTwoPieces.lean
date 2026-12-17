import Foliation.Curves.GaloisCharts.CoarseModelSeparated
import Foliation.Curves.GaloisCharts.NormalModelChartsValuation
import Foliation.Curves.GlobalStep.ZariskiModelSpaces

universe u

namespace Foliation.Curves.GaloisCharts

open Statement.CompleteModels Compat.Torification

theorem existsCommonCentreOnPieces : ExistsCommonCentreOnPieces.{u} := by
  intro k K _ _ _ _ D _ sX AX sW AW m hS A₁ G₁ l₁ hP1 A₂ G₂ l₂ hP2 V hV h1 h2
  have hb := Desingularization.SemistableReduction.BirationalAlgebra.subalgebraSpectrumProperties k
  obtain ⟨-, -, ⟨-, hsep, -⟩, -⟩ := hS
  let S : Subalgebra k K := GlobalStep.subalgebraOfValuationSubring V hV
  have hSloc : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra S := (hb.val (GlobalStep.mem_or_inv_mem_subalgebraOfValuationSubring V hV)).1
  obtain ⟨R₁, ⟨hR1, hd1⟩, -⟩ := hb.centre hSloc (show A₁ ≤ S from fun x hx => h1 hx)
  obtain ⟨R₂, ⟨hR2, hd2⟩, -⟩ := hb.centre hSloc (show A₂ ≤ S from fun x hx => h2 hx)
  have hl1 : IsLocalRingOfPiece k A₁ R₁ := (isLocalRingOfPiece_iff_mem_spec' A₁ R₁).2 hR1
  have hl2 : IsLocalRingOfPiece k A₂ R₂ := (isLocalRingOfPiece_iff_mem_spec' A₂ R₂).2 hR2
  have hm1 : IsLocalRingOfModel k AW R₁ := hP1.2.2.2.1 R₁ hl1
  have hm2 : IsLocalRingOfModel k AW R₂ := hP2.2.2.2.1 R₂ hl2
  have hdom1 : RingDominates (R₁ : Set K) (V : Set K) := GlobalStep.ringDominates_iff_dominates.2 hd1
  have hdom2 : RingDominates (R₂ : Set K) (V : Set K) := GlobalStep.ringDominates_iff_dominates.2 hd2
  have heq : R₁ = R₂ := hsep V hV R₁ R₂ hm1 hm2 hdom1 hdom2
  subst heq
  exact ⟨R₁, hl1, hl2, hdom1⟩
