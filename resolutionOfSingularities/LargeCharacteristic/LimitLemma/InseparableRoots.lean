import LargeCharacteristic.LimitLemma.InseparableStep

noncomputable section

namespace LargeCharacteristic

open MvPowerSeries
open scoped ENNReal NNReal

universe u

namespace LimitLemma

namespace ProjectedData

variable {p n : ℕ} {g : Gauge (n + 2)} {S : Setting.{u} p (n + 2)} [Fact p.Prime]
  {P : ProjectedData g S} {sc : P.ScaleData} {pr : P.ScalePair sc} {ep0 : ℝ}
  {D : WeierstrassData P sc pr ep0}

abbrev insepRoots_iota (RC : RootCluster D) :
    PowerSeries (MvPowerSeries (Fin (n + 1)) S.k) →+* RootClosure (PowerSeries RC.adj) :=
  (algebraMap (PowerSeries RC.adj) _).comp
    (PowerSeries.map (algebraMap (MvPowerSeries (Fin (n + 1)) S.k) RC.adj))

def insepRoots_thAdj (RC : RootCluster D) (a : Fin D.W.natDegree)
    (c : MvPowerSeries (Fin (n + 1)) S.k) : RC.adj :=
  ⟨RC.th a, Algebra.subset_adjoin ⟨a, rfl⟩⟩ - algebraMap _ RC.adj c

def insepRoots_thField (RC : RootCluster D) (a : Fin D.W.natDegree)
    (c : MvPowerSeries (Fin (n + 1)) S.k) : RC.rootField :=
  ⟨RC.th a, IntermediateField.subset_adjoin _ _ ⟨a, rfl⟩⟩ - algebraMap _ RC.rootField c

def insepRoots_G0 (RC : RootCluster D) {om : Fin (n + 1) → ℝ}
    (Dt : TauDerivation S.k (Fin (n + 1)) om)
    (φ : MvPowerSeries (Fin (n + 1)) S.k ≃ₐ[S.k] MvPowerSeries (Fin (n + 1)) S.k)
    (a0 : Fin D.W.natDegree) (c : MvPowerSeries (Fin (n + 1)) S.k) :
    RootClosure (PowerSeries RC.adj) :=
  ((D.W.comp (Polynomial.X + Polynomial.C c)).map ((insepRoots_iota RC).comp (Dt.conj φ))).eval
    (algebraMap (PowerSeries RC.adj) _ (PowerSeries.C (insepRoots_thAdj RC a0 c)))

end ProjectedData

end LimitLemma

end LargeCharacteristic
