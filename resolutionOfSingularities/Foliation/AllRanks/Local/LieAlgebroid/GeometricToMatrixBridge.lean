import Foliation.AllRanks.Local.LieAlgebroid.Equivariance

universe u

namespace Foliation.AllRanks.Local.LieAlgebroid

open Curves.Local.Derivations Curves.Local.ThickTowers Statement.RationalCharts Slicing Splitting

theorem residueAlgebroidExists_of_lemmas (h2 : ResidueLieAlgebroidStructure.{u}) (h3 : PhiUltrametricAndBracketCompatible.{u}) (h4 : ResidueConnectionsFlat.{u}) (h5 : ResidueDataSymmetries.{u})
    (h11 : IsotropyActsWithoutNilpotents.{u}) : ExistsMatrixModelOfResidueAlgebroid.{u} := by
  intro k Ω E _ _ _ _ _ _ _ n ρ D ch hok hcont
  obtain ⟨ha, ⟨cst, hcst⟩, ⟨ab, hab⟩, hrest, -⟩ := h2 k Ω E n ρ D ch hok hcont
  choose anc hanc _ using fun j => (ha (ch.basis j) (hok.isHomogeneousBasis.inTTxi j)).2
  obtain ⟨⟨B1, hB1⟩, ⟨B2, hB2⟩, h4r⟩ := h4 k Ω E n ρ D ch hok hcont anc hanc
  let bd : ResidueAlgebroidData (k := k) (Ω := Ω) ρ D.numBoundary ch.firstNormalRank ch.complementLength := ⟨anc, cst, ab, B1, B2⟩
  have hbd : bd.IsOfChoice ch := ⟨hanc, hcst, hab, hB1, hB2⟩
  obtain ⟨hcK, habK, hmem, hself, hanti, hbrk, hjac, hiso, hdeg⟩ := hrest anc cst ab hanc hcst hab
  have hab3 := h3.2 k Ω E n ρ D ch hok hcont anc cst ab hanc hcst hab
  obtain ⟨hB2K, hB2deg, hF1, hF2, hc⟩ := h4r bd hbd
  obtain ⟨hfin, h5r⟩ := h5 k Ω E n ρ D ch hok hcont
  refine ⟨hfin, bd, hbd, ⟨hmem, hself, hanti, hbrk, hab3, hjac⟩, hF1, hF2,
    h11 k Ω E n ρ D ch hok hcont bd hbd, hc, hcK, habK, hB2K, hdeg, hB2deg, hiso, (h5r bd hbd).1, (h5r bd hbd).2⟩

theorem residueAlgebroidExists_of_gradings (h2 : ResidueLieAlgebroidStructure.{u}) (h3 : PhiUltrametricAndBracketCompatible.{u}) (h11 : IsotropyActsWithoutNilpotents.{u}) (hgc : ResidueStructureConstantsGraded.{u})
    (hgb : ConnectionResidueMatricesGraded.{u}) : ExistsMatrixModelOfResidueAlgebroid.{u} :=
  residueAlgebroidExists_of_lemmas h2 h3 (normalConnections_of_grading h2 hgb) (symmetries_of_gradings h2 hgc hgb) h11

end Foliation.AllRanks.Local.LieAlgebroid
