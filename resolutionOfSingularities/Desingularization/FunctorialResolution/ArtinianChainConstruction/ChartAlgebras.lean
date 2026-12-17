import Desingularization.FunctorialResolution.ChainConstruction.Definitions
import Desingularization.FunctorialResolution.FiberPointConstruction.ChainData
import Desingularization.FunctorialResolution.GoodSetups.Definitions
import Desingularization.FunctorialResolution.GroupoidSmoothness.JetPresentation.BigradedDataAndJets
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ReesData
import Desingularization.FunctorialResolution.IntegralClosureOfBlowupAlgebra
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
namespace Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartAlgebras
universe u

section

noncomputable section

section

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K]

def _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra {mc : ℕ} (cc : Fin mc → K) (b : K) : Subalgebra A K :=
  _root_.Desingularization.FunctorialResolution.integralClosureOfBlowupAlgebra (Set.range (algebraMap A K)) (Set.range cc) b

def _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.secondBlowupChartAlgebra {mc : ℕ} (cc : Fin mc → K) {mn : Fin mc → ℕ} (nnG : ∀ i, Fin (mn i) → K) (i : Fin mc) (l : Fin (mn i)) :
    Subalgebra A K :=
  _root_.Desingularization.FunctorialResolution.integralClosureOfBlowupAlgebra (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (cc i) : Set K) (Set.range (nnG i)) (nnG i l)

def _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.awayToFractions (x : K) (hx : IsUnit x) : Localization.Away x →+* K :=
  IsLocalization.Away.lift (S := Localization.Away x) x (g := RingHom.id K) (by simpa using hx)

def _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.IsReesChartEmbedding (Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K) (𝔈 : Submodule A K) (IS : Ideal A) (c c' : K) (hc : c ∈ Q.piece (0 + 1, 0))
    (hc' : c' ∈ Q.piece (0, 0 + 1)) (ρ : _root_.Desingularization.FunctorialResolution.GoodSetups.normalizedBlowupChartAway (𝔈 * (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS)) (c * c') →+* Q.Chart hc hc') : Prop :=
  Function.Injective ρ ∧
  (∀ (j : ℕ) (x : K) (hx : x ∈ Q.piece (j, j)) (y : _root_.Desingularization.FunctorialResolution.GoodSetups.normalizedBlowupChartAway (𝔈 * (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS)) (c * c')),
    (y : Localization.Away (c * c')) = algebraMap K _ x * IsLocalization.Away.invSelf (c * c') ^ j →
      ρ y = algebraMap Q.bigradedAlgebra (Q.Chart hc hc') (Q.generator hx) * IsLocalization.Away.invSelf (Q.generator hc * Q.generator hc') ^ j) ∧
  ∀ z : Q.Chart hc hc', (∃ (j : ℕ) (x : K) (hx : x ∈ Q.piece (j, j)),
      z = algebraMap Q.bigradedAlgebra (Q.Chart hc hc') (Q.generator hx) * IsLocalization.Away.invSelf (Q.generator hc * Q.generator hc') ^ j) ↔
    z ∈ Set.range ρ

def _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.IsCenterGeneratorFamily (IS : Ideal A) {mc : ℕ} (cc : Fin mc → K) {mn : Fin mc → ℕ} (nnG : ∀ i, Fin (mn i) → K) : Prop :=
  (∀ i l, nnG i l ∈ _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (cc i) ∧ nnG i l ∈ nonZeroDivisors K) ∧
  (∀ i l, nnG i l ∈ Submodule.span (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (cc i)) (algebraMap A K '' (IS : Set A))) ∧
  (∃ e : ℕ, ∀ i, ∀ s ∈ IS ^ e, algebraMap A K s ∈ Submodule.span (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (cc i)) (Set.range (nnG i))) ∧
  (∀ i i', Submodule.span (Algebra.adjoin A ((_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (cc i) : Set K) ∪ _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (cc i')))
      (Set.range (nnG i)) =
    Submodule.span (Algebra.adjoin A ((_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (cc i) : Set K) ∪ _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (cc i')))
      (Set.range (nnG i')))

def _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.IsJetGeneratorFamily (IS : Ideal A) {mc : ℕ} (cc : Fin mc → K) {mn : Fin mc → ℕ} (nnG : ∀ i, Fin (mn i) → K)
    {mJ : ∀ i, Fin (mn i) → ℕ} (JG : ∀ i l, Fin (mJ i l) → K) : Prop :=
  (∀ i l l', JG i l l' ∈ _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.secondBlowupChartAlgebra (A := A) cc nnG i l ∧ JG i l l' ∈ nonZeroDivisors K) ∧
  (∃ e : ℕ, ∀ i l, ∀ s ∈ IS ^ e, algebraMap A K s ∈
    Submodule.span (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.secondBlowupChartAlgebra (A := A) cc nnG i l) (Set.range (JG i l))) ∧
  (∀ i l i' l', Submodule.span (Algebra.adjoin A ((_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.secondBlowupChartAlgebra (A := A) cc nnG i l : Set K) ∪ _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.secondBlowupChartAlgebra (A := A) cc nnG i' l'))
      (Set.range (JG i l)) =
    Submodule.span (Algebra.adjoin A ((_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.secondBlowupChartAlgebra (A := A) cc nnG i l : Set K) ∪ _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.secondBlowupChartAlgebra (A := A) cc nnG i' l'))
      (Set.range (JG i' l')))

def _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.fittingIdealImage (k : Type u) [Field k] [Algebra k A] (Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K) (𝔈 : Submodule A K) (IS : Ideal A) (s : Finset ℕ)
    (e : ℕ → K) (c c' : K) (hc : c ∈ Q.piece (0 + 1, 0)) (hc' : c' ∈ Q.piece (0, 0 + 1)) (hu : IsUnit (c * c'))
    (ρ : _root_.Desingularization.FunctorialResolution.GoodSetups.normalizedBlowupChartAway (𝔈 * (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS)) (c * c') →+* Q.Chart hc hc') : Set K :=
  (fun y : _root_.Desingularization.FunctorialResolution.GoodSetups.normalizedBlowupChartAway (𝔈 * (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS)) (c * c') => _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.awayToFractions (c * c') hu (y : Localization.Away (c * c'))) ''
    (Ideal.comap ρ (_root_.Desingularization.FunctorialResolution.ChainConstruction.weightedFittingIdeal k Q hc hc' s e) : Set (_root_.Desingularization.FunctorialResolution.GoodSetups.normalizedBlowupChartAway (𝔈 * (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS)) (c * c')))

def _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.CenterGeneratorsAgreeWithFitting (k : Type u) [Field k] [Algebra k A] (Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K) (𝔈 : Submodule A K) (IS : Ideal A) (s : Finset ℕ)
    (e : ℕ → K) {mc : ℕ} (cc : Fin mc → K) {mn : Fin mc → ℕ} (nnG : ∀ i, Fin (mn i) → K) : Prop :=
  ∀ (i : Fin mc) (c c' : K) (hc : c ∈ Q.piece (0 + 1, 0)) (hc' : c' ∈ Q.piece (0, 0 + 1)),
    c ∈ 𝔈 → c' ∈ 𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS → ∀ (hu : IsUnit (c * c'))
    (ρ : _root_.Desingularization.FunctorialResolution.GoodSetups.normalizedBlowupChartAway (𝔈 * (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS)) (c * c') →+* Q.Chart hc hc'), _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.IsReesChartEmbedding Q 𝔈 IS c c' hc hc' ρ →
      Submodule.span (Algebra.adjoin A ((_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (cc i) : Set K) ∪ _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (c * c')))
          (Set.range (nnG i)) =
        Submodule.span (Algebra.adjoin A ((_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (cc i) : Set K) ∪ _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (c * c')))
          (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.fittingIdealImage k Q 𝔈 IS s e c c' hc hc' hu ρ)

def _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.SecondChartsLocallyCovered (k : Type u) [Field k] [Algebra k A] (Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K) (𝔈 : Submodule A K) (IS : Ideal A) (s : Finset ℕ)
    (e : ℕ → K) {mc : ℕ} (cc : Fin mc → K) {mn : Fin mc → ℕ} (nnG : ∀ i, Fin (mn i) → K) : Prop :=
  ∀ (i : Fin mc) (l : Fin (mn i)) (𝔓 : Ideal (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.secondBlowupChartAlgebra (A := A) cc nnG i l)), 𝔓.IsPrime →
    IS.map (algebraMap A (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.secondBlowupChartAlgebra (A := A) cc nnG i l)) ≤ 𝔓 →
    ∃ (c c' : K) (hc : c ∈ Q.piece (0 + 1, 0)) (hc' : c' ∈ Q.piece (0, 0 + 1)) (_ : c ∈ 𝔈) (_ : c' ∈ 𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS)
      (hu : IsUnit (c * c')) (ρ : _root_.Desingularization.FunctorialResolution.GoodSetups.normalizedBlowupChartAway (𝔈 * (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS)) (c * c') →+* Q.Chart hc hc')
      (_ : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.IsReesChartEmbedding Q 𝔈 IS c c' hc hc' ρ) (g : _root_.Desingularization.FunctorialResolution.GoodSetups.normalizedBlowupChartAway (𝔈 * (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS)) (c * c'))
      (_ : g ∈ Ideal.comap ρ (_root_.Desingularization.FunctorialResolution.ChainConstruction.weightedFittingIdeal k Q hc hc' s e))
      (_ : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.awayToFractions (c * c') hu (g : Localization.Away (c * c')) ∈ nonZeroDivisors K)
      (t : K) (ht : t ∈ _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.secondBlowupChartAlgebra (A := A) cc nnG i l) (t' : K),
      (⟨t, ht⟩ : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.secondBlowupChartAlgebra (A := A) cc nnG i l) ∉ 𝔓 ∧ t ∈ nonZeroDivisors K ∧ t' ∈ nonZeroDivisors K ∧
      let Xg : Subalgebra A K := _root_.Desingularization.FunctorialResolution.integralClosureOfBlowupAlgebra (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (c * c') : Set K) (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.fittingIdealImage k Q 𝔈 IS s e c c' hc hc' hu ρ)
        (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.awayToFractions (c * c') hu (g : Localization.Away (c * c')))
      t' ∈ Xg ∧ _root_.Desingularization.FunctorialResolution.ChainConstruction.adjoinInverse (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.secondBlowupChartAlgebra (A := A) cc nnG i l) t = _root_.Desingularization.FunctorialResolution.ChainConstruction.adjoinInverse Xg t'

end

def _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.BlowupChartsLocallyCoveredByProductCharts : Prop :=
  ∀ (A K : Type u) [CommRing A] [CommRing K] [Algebra A K] (𝔈 : Submodule A K) (IS : Ideal A)
    (mc : ℕ) (cc : Fin mc → K), Submodule.span A (Set.range cc) = 𝔈 * (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS) → (∀ i, IsUnit (cc i)) →
    (∀ (a b : ℕ) (cg : Fin a → K) (cg' : Fin b → K), Submodule.span A (Set.range cg) = 𝔈 →
      Submodule.span A (Set.range cg') = 𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS → (∀ j j', IsUnit (cg j * cg' j')) →
      ∀ (i : Fin mc) (𝔮 : Ideal (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (cc i))), 𝔮.IsPrime →
        ∃ (j : Fin a) (j' : Fin b) (t : K) (ht : t ∈ _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (cc i)) (t' : K),
          (⟨t, ht⟩ : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (cc i)) ∉ 𝔮 ∧ t ∈ nonZeroDivisors K ∧ t' ∈ nonZeroDivisors K ∧
          t' ∈ _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (cg j * cg' j') ∧
          _root_.Desingularization.FunctorialResolution.ChainConstruction.adjoinInverse (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (cc i)) t = _root_.Desingularization.FunctorialResolution.ChainConstruction.adjoinInverse (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (cg j * cg' j')) t') ∧
    ∀ (i : Fin mc) (R : Subalgebra A K), _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (cc i) ≤ R → ∀ (P : Ideal R) [P.IsPrime],
      ∃ t ∈ nonZeroDivisors (Localization.AtPrime P), IS.map (algebraMap A (Localization.AtPrime P)) = Ideal.span {t}

def _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.IntegralClosureFiniteOverIntermediate : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (A K : Type u) [CommRing A] [Algebra k A] [CommRing K] [Algebra A K],
    Algebra.FiniteType k A → IsReduced A → IsReduced K → ∀ R' : Subalgebra A K, R'.FG → IsLocalization (nonZeroDivisors R') K →
    ∀ R : Subalgebra A K, R.FG → R' ≤ R → ((integralClosure R K).restrictScalars A).FG

end

noncomputable def _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.localizedChartAlgebra {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] (k : Type u) [Field k] [Algebra k A] (Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K)
    (𝔈 : Submodule A K) (IS : Ideal A) (s : Finset ℕ) (e : ℕ → K) {mc : ℕ} (cc : Fin mc → K) (c c' : K)
    (hc : c ∈ Q.piece (0 + 1, 0)) (hc' : c' ∈ Q.piece (0, 0 + 1)) (hu : IsUnit (c * c'))
    (ρ : _root_.Desingularization.FunctorialResolution.GoodSetups.normalizedBlowupChartAway (𝔈 * (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS)) (c * c') →+* Q.Chart hc hc')
    (g : _root_.Desingularization.FunctorialResolution.GoodSetups.normalizedBlowupChartAway (𝔈 * (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS)) (c * c')) : Subalgebra A K :=
  _root_.Desingularization.FunctorialResolution.integralClosureOfBlowupAlgebra (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (c * c') : Set K) (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.fittingIdealImage k Q 𝔈 IS s e c c' hc hc' hu ρ)
    (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.awayToFractions (c * c') hu (g : Localization.Away (c * c')))

end

end Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartAlgebras
