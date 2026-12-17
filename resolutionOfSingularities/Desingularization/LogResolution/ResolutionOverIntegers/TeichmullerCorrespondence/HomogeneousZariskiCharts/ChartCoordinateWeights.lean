import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.ChartCoordinateProducts
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TorsorProductCharts

section
variable {T : Type*} {r : ℕ} {I : Finset (Fin r)} {J : Finset T} (μ : {i // i ∈ I} ≃ {l // l ∈ J})

def productCoordWeights {j : ℕ} (wt : T → Fin j → ℤ) (wz : Fin r → Fin j → ℤ) : Fin r ⊕ {l // l ∉ J} ⊕ {i // i ∈ I} → Fin j → ℤ
  | Sum.inl i => if hi : i ∈ I then wt (μ ⟨i, hi⟩).1 + wz i else wz i
  | Sum.inr (Sum.inl l) => wt l.1
  | Sum.inr (Sum.inr i) => wz i.1

end
end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TorsorProductCharts
