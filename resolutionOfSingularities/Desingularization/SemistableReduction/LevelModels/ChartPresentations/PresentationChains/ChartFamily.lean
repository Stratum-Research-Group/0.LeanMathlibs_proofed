import Desingularization.SemistableReduction.GlobalPresentations.StablePresentations
import Desingularization.NormalizedBlowupModels.ToricLogRegularity
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BlowupFamilies.PresentationChain
open Desingularization.SemistableReduction Desingularization
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

structure ChartFamily (V : Desingularization.LogRegularModels.Model k K) where
  ι : Type
  fin : Finite ι
  A : ι → Subalgebra k K
  p : ι → LocalPresentation k K
  chart : ∀ i, Desingularization.LogRegularModels.IsAffineChart (A i) ∧ Desingularization.LogRegularModels.spec (A i) ⊆ V ∧ (p i).IsAlgebraicOn (A i) ∧ (p i).IsGroupLaw
  cover : ∀ R ∈ V, ∃ i, R ∈ Desingularization.LogRegularModels.spec (A i)
  vt : Set (Subalgebra k K)
  compat : ∀ i l, ∀ R ∈ Desingularization.LogRegularModels.spec (A i) ∩ Desingularization.LogRegularModels.spec (A l), ((p i).T = (p l).T ∧ (p i).N = (p l).N) ∧
    (R ∈ vt → ∃ c, IsReparametrization R c ∧ ∀ f, (p l).τ f = subst c ((p i).τ f))

def ChartFamily.presAt {V : Desingularization.LogRegularModels.Model k K} (M : ChartFamily V) (R : Subalgebra k K) : Set (LocalPresentation k K) :=
  {p | ∃ i, p = M.p i ∧ ∃ R₀ ∈ Desingularization.LogRegularModels.spec (M.A i), Desingularization.LogRegularModels.Dominates R R₀}

def ChartFamily.IsStable {V : Desingularization.LogRegularModels.Model k K} (M : ChartFamily V) (W : Desingularization.LogRegularModels.Model k K) (J : Desingularization.LogRegularModels.IdealSheaf k K) : Prop :=
  ∀ R ∈ W, ∀ p ∈ M.presAt R, ∀ f ∈ J R, HasCoeffsIn (Desingularization.LogRegularModels.integralClosureIdeal R (J R)) (p.τ f)

def ChartFamily.IsStrictlyStable {V : Desingularization.LogRegularModels.Model k K} (M : ChartFamily V) (W : Desingularization.LogRegularModels.Model k K) (J : Desingularization.LogRegularModels.IdealSheaf k K) : Prop :=
  ∀ R ∈ W, ∀ p ∈ M.presAt R, ∀ f ∈ J R, HasCoeffsIn (J R) (p.τ f)

structure PresentationChain {j} (F : Desingularization.LogRegularModels.TorusInvariantPair k K j) (V : Desingularization.LogRegularModels.Model k K) where
  tor : LocalPresentation k K
  isTor : IsTorusPresentation F.G tor
  M : List (ChartFamily V)
  πst : ∀ m ∈ M, m.IsStable V (Desingularization.LogRegularModels.pullback F.X F.π)
  rad : ∀ m ∈ M, ∀ i, (m.p i).T = 0 ∨ ∀ R ∈ Desingularization.LogRegularModels.spec (m.A i), (m.p i).T ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback F.X F.π) R
  commT : ∀ m ∈ M, ∀ R ∈ V, (1 : K) ∉ Desingularization.LogRegularModels.pullback F.X F.π R → ∀ q ∈ m.presAt R, Commutes R tor q
  comm : M.Pairwise fun m m' => ∀ R ∈ V, (1 : K) ∉ Desingularization.LogRegularModels.pullback F.X F.π R → ∀ p ∈ m.presAt R, ∀ q ∈ m'.presAt R, Commutes R p q
  vt : ∀ m ∈ M, ∀ R ∈ V, (1 : K) ∉ Desingularization.LogRegularModels.pullback F.X F.π R → R ∈ m.vt

def _root_.Desingularization.SemistableReduction.BallPresentations.PresentationFamily.toChartFamily {V : Desingularization.LogRegularModels.Model k K} (m : Desingularization.SemistableReduction.BallPresentations.PresentationFamily V) : Desingularization.SemistableReduction.BlowupFamilies.PresentationChain.ChartFamily V :=
  { ι := m.ι, fin := m.fin, A := m.A, p := m.p, chart := m.chart, cover := m.cover, vt := Set.univ,
    compat := fun i l R hR => by
      obtain ⟨hT, c, hc, h⟩ := m.compat i l R hR
      exact ⟨⟨hT, hc.2.choose.symm⟩, fun _ => ⟨c, hc, h⟩⟩ }

def _root_.Desingularization.SemistableReduction.BallPresentations.PresentationChain.toChartFamily {j} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {V} (c : Desingularization.SemistableReduction.BallPresentations.PresentationChain F V) : Desingularization.SemistableReduction.BlowupFamilies.PresentationChain.PresentationChain F V :=
  { tor := c.tor, isTor := c.isTor, M := c.M.map Desingularization.SemistableReduction.BallPresentations.PresentationFamily.toChartFamily,
    πst := by intro m hm; obtain ⟨m₀, h₀, rfl⟩ := List.mem_map.1 hm; exact c.πst m₀ h₀
    rad := by intro m hm; obtain ⟨m₀, h₀, rfl⟩ := List.mem_map.1 hm; exact c.rad m₀ h₀
    commT := by intro m hm R hR _; obtain ⟨m₀, h₀, rfl⟩ := List.mem_map.1 hm; exact c.commT m₀ h₀ R hR
    comm := by rw [List.pairwise_map]; exact c.comm.imp (fun h R hR _ => h R hR)
    vt := by intro m hm R _ _; obtain ⟨m₀, h₀, rfl⟩ := List.mem_map.1 hm; exact Set.mem_univ R }

def IsRelativelyLogSubmersive (π : Desingularization.LogRegularModels.IdealSheaf k K) (R : Subalgebra k K) (ϖ : K) (s : PowerSeriesMap K) : Prop :=
  ∃ (c : Desingularization.LogRegularModels.LogCoordinates R (π R)) (i₀ : Fin c.r) (a : ({i : Fin c.r // i ≠ i₀} ⊕ Fin c.c ⊕ Fin c.d) → s.σ),
    (c.e i₀ : K) = ϖ ∧
    Desingularization.LogRegularModels.IsUnitIn R (Matrix.det (Matrix.of fun i l => coeff (Finsupp.single (a l) 1)
      (Sum.elim (fun i : {i : Fin c.r // i ≠ i₀} => C ((c.e i.1 : K)⁻¹) * s.τ (c.e i.1))
        (Sum.elim (fun i => s.τ (c.y i)) (fun i => s.τ (c.W i))) i)))

def PresentationChain.IsWordAt {j} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {V} (c : PresentationChain F V) (R : Subalgebra k K)
    (l : List (LocalPresentation k K)) : Prop :=
  ∃ l', l = c.tor :: l' ∧ List.Forall₂ (fun (m : ChartFamily V) p => p ∈ m.presAt R) c.M l'

def PresentationChain.IsStable {j} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {V} (c : PresentationChain F V) (W : Desingularization.LogRegularModels.Model k K) (J : Desingularization.LogRegularModels.IdealSheaf k K) : Prop :=
  F.IsAdmissibleIdeal W J ∧ ∀ m ∈ c.M, m.IsStable W J

end Desingularization.SemistableReduction.BlowupFamilies.PresentationChain
