import Foliation.AllRanks.Global.Stages.MoveTransformsByKind

noncomputable section

namespace Foliation.AllRanks.Global.Stages

open Resolution

universe u

def ChartRestrictionTransformsJoin : Prop :=
  ∀ {T1 : Type u} [CommRing T1] [IsDomain T1] [IsLocalRing T1]
    {M M' : Type u} [CommRing M] [CommRing M'] (Δ : DerivationDatum M) (Δ' : DerivationDatum M'), Δ'.IsLieDatum →
    ∀ {r r' : ℕ} (hr : Δ.rank = r) (hr' : Δ'.rank = r') (cl : BlowupChartData M r) (c' : BlowupChartData M' r') (v' : List ℚ),
    cl.ChartHypotheses Δ hr (1 :: v') → c'.ChartHypotheses Δ' hr' v' → ∀ (h0 : 0 < cl.numContacts), cl.contact ⟨0, h0⟩ ∈ Δ.ideal → cl.invariant ⟨0, h0⟩ = 1 →
    ∀ (p2 : M →+* M') (ρ2 : (Fin Δ.rank → M) → (Fin Δ'.rank → M')),
    IsRestrictionDatum Δ (cl.contact ⟨0, h0⟩) (fun j => cl.transversalField ⟨0, h0⟩ (Fin.cast hr j)) Δ' p2 ρ2 →
    c'.denominator = cl.denominator → c'.exponent = cl.exponent → c'.radicand = p2 cl.radicand → (∀ e, c'.reesIdeal e = (cl.reesIdeal e).map p2) →
    ∀ (Dt : Fin r → IntDerivation cl.AdjoinRadicalAway), cl.IsActionExtension Δ hr Dt → ∀ (D1c : DerivationDatum cl.chartRing), cl.IsChartDatum Δ hr Dt D1c →
    ∀ (DtM : Fin r' → IntDerivation c'.AdjoinRadicalAway), c'.IsActionExtension Δ' hr' DtM → ∀ (D1M : DerivationDatum c'.chartRing), c'.IsChartDatum Δ' hr' DtM D1M →
    ∀ (πl : cl.chartRing →+* T1) (π'' : c'.chartRing →+* T1),
    (∀ f, π'' (algebraMap M' c'.chartRing (p2 f)) = πl (algebraMap M cl.chartRing f)) → π'' c'.radicalInChart = πl cl.radicalInChart →
    πl cl.radicalInChart ≠ 0 → ∀ (n n' : ℕ), n' + 1 = n →
    (⟨cl.chartRing, D1c, n, πl⟩ : PointedDatum.{u, u} T1).IsDatumWithIdealInKer → (⟨c'.chartRing, D1M, n', π''⟩ : PointedDatum.{u, u} T1).IsDatumWithIdealInKer →
    MoveZigzag (⟨cl.chartRing, D1c, n, πl⟩ : PointedDatum.{u, u} T1) ⟨c'.chartRing, D1M, n', π''⟩

end Foliation.AllRanks.Global.Stages

end
