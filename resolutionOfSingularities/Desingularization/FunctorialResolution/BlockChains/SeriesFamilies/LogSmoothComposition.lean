import Desingularization.SemistableReduction.SeriesFamilies.LogSmoothComposition
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.PresentationChains
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies.ChainLiftsToEquivariant
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

lemma _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.ChainLiftsToEquivariant.isLogSmooth_composeList_of_isUnitIn_radius (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hI : CoherentIdealProperties k) (hM : NormalizedBlowupModelProperties k) (hCh : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.PresentationChainWordProperties k) (hSA : CoeffSpanProperties k) (hK : CoeffPreservationProperties k)
    (hSubm : LogSubmersiveOfIsUnitLogJacobian k) {j} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {W V V' : Desingularization.LogRegularModels.Model k K} (c : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.PresentationChain F V) (hW : F.IsNormalizedBlowupModel W)
    (hVW : Desingularization.LogRegularModels.IsOpenSubspace V W) (hinv : F.G.IsCoveredByInvariantCharts V) (hVv : Desingularization.LogRegularModels.IsNormalVariety V) (hV' : Desingularization.LogRegularModels.IsNormalVariety V') (heqv : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.IsEquivariant c V')
    (π' : Desingularization.LogRegularModels.IdealSheaf k K) {m : PresentationFamily V} (hm : m ∈ c.M) {R R₀ : Subalgebra k K} (hR : R ∈ V') (hR₀ : R₀ ∈ V)
    (hd : Desingularization.LogRegularModels.Dominates R R₀) {q : LocalPresentation k K} (hq : q ∈ m.presentationsAt R) (hU : Desingularization.LogRegularModels.IsUnitIn R q.T)
    (h1 : π' R ⊆ Desingularization.LogRegularModels.radical R (Desingularization.LogRegularModels.pullback F.X F.π R)) (h2 : ∃ f ∈ π' R, f ≠ 0) (h3 : Desingularization.LogRegularModels.IsLogRegular (Desingularization.LogRegularModels.pullback F.X F.π) R)
    (h4 : Desingularization.LogRegularModels.pullback F.X F.π R ⊆ Desingularization.LogRegularModels.radical R (π' R)) : IsLogSubmersive π' R (composeList [c.tor, q]) := by
  set π := Desingularization.LogRegularModels.pullback F.X F.π with hπdef
  have hRpt : IsPoint R := by obtain ⟨A, hA, hRA, _⟩ := hV.pt hV' hR; exact ⟨A, hA, hRA⟩
  have hRloc : IsLocalSubalgebra R := (hB.pt hRpt).1
  have hq0 : q ∈ m.presentationsAt R₀ := by rw [← hCh.at_dom m hVv hR₀ hRloc hd]; exact hq
  have hTA : q.T ∈ R₀ := by
    obtain ⟨i, rfl, R₁, hR₁, hd1⟩ := hq0
    exact hd1.1 (le_of_mem_spec hB hR₁ ((m.chart i).2.2.1.1))
  have hU0 : Desingularization.LogRegularModels.IsUnitIn R₀ q.T := by
    by_contra h
    exact (hd.2 ⟨hTA, h⟩).2 hU
  obtain ⟨c0, a, hdet⟩ := c.unit m hm R₀ hR₀ q hq0 hU0
  obtain ⟨C1⟩ := h3
  have hradeq : Desingularization.LogRegularModels.radical R (π' R) = Desingularization.LogRegularModels.radical R (π R) := Set.Subset.antisymm (radical_subset_of_subset h1) (radical_subset_of_subset h4)
  have hbd : ∃ a₀ ∈ C1.Q, (∀ a ∈ C1.Q, ∃ n : ℕ, n • a₀ - a ∈ C1.Q) ∧
      Desingularization.LogRegularModels.radical R (π' R) = Desingularization.LogRegularModels.radical R {((∏ i, C1.e i ^ a₀ i : Kˣ) : K)} := by
    obtain ⟨a₀, g1, g2, g3⟩ := C1.bdry
    exact ⟨a₀, g1, g2, hradeq.trans g3⟩
  have hgood' : Desingularization.LogRegularModels.IsLogRegular π' R := ⟨{ C1 with bdry := hbd }⟩
  have hkt : PreservesCoeffs c.tor.τ R := heqv R hR c.tor (Or.inl rfl)
  have hkq : PreservesCoeffs q.τ R := heqv R hR q (Or.inr ⟨m, hm, hq⟩)
  obtain ⟨τ, hτ, hτm⟩ := hSA.word_hom [c.tor, q]
  have hτf : (τ : K → MvPowerSeries (composeList [c.tor, q]).σ K) = (composeList [c.tor, q]).τ := funext hτ
  have hkτ : PreservesCoeffs τ R := by
    rw [hτf]
    refine hSA.word_keeps _ (zero_mem R) ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact hkt
    · exact hkq
  have hπ0 : π R₀ ⊆ R₀ := pull_subset hI hM hV hW hVW hR₀
  have hπR : π R = Desingularization.LogRegularModels.spanIn R (π R₀) := pull_eq_spanIn_of_dominates hI hM hW hVW hVv hR₀ hRloc hd
  have hπsub : π R ⊆ R := by rw [hπR]; exact spanIn_subset_of_subset (hπ0.trans hd.1)
  have hkrad : ∀ p, _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.IsMember c R p → PreservesCoeffs p.τ R → PreservesCoeffs p.τ (Desingularization.LogRegularModels.radical R (π R)) := fun p hp hkp =>
    hK.krad p.τ hkp hπsub (hCh.mono_eqv c hW hVW hinv R hRpt ⟨R₀, hR₀, hd⟩ p hp hkp).1
  have hkτr : PreservesCoeffs τ (Desingularization.LogRegularModels.radical R (π R)) := by
    rw [hτf]
    refine hSA.word_keeps _ ⟨zero_mem R, 1, by rw [pow_one]; exact zero_mem (Submodule.span R (π R))⟩ ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact hkrad _ (Or.inl rfl) hkt
    · exact hkrad _ (Or.inr ⟨m, hm, hq⟩) hkq
  have hcoef : ∀ f ∈ π' R, HasCoeffsIn (Desingularization.LogRegularModels.radical R (π' R)) (τ f) := by
    intro f hf
    rw [hradeq]
    exact hkτr f (h1 hf)
  have hmono : ∀ b ∈ c0.Q, (laurentMonomial c0.e b : K) ∈ Desingularization.LogRegularModels.monomials π' R := by
    intro b hb
    refine ⟨hd.1 (laurentMonomial_mem c0 hb), Units.ne_zero _, ?_⟩
    refine h1.trans (radical_subset_of_subset ?_)
    rw [hπR]
    refine spanIn_subset_rad_of_subset ?_
    exact (subset_rad_laurentMonomial c0 hπ0 hb).trans (radical_subset_radical_of_le hd.1)
  have hy : ∀ i, c0.y i ∈ R := fun i => by
    have h5 : c0.y i ∈ Desingularization.LogRegularModels.spanIn R₀ ({f | ∃ a ∈ c0.Q, a ≠ 0 ∧ f = ((∏ i, c0.e i ^ a i : Kˣ) : K)} ∪ Set.range c0.y) :=
      Submodule.subset_span (Or.inr ⟨i, rfl⟩)
    rw [← c0.maxl] at h5
    exact hd.1 h5.1
  have hWm : ∀ i, c0.W i ∈ R := fun i => by
    have h5 := c0.res.1 (MvPolynomial.X i) (MvPolynomial.X_ne_zero i)
    rw [MvPolynomial.aeval_X] at h5
    exact hd.1 h5.1
  have he : ∀ i, ∃ m ∈ Desingularization.LogRegularModels.monomials π' R, ∃ m' ∈ Desingularization.LogRegularModels.monomials π' R, (c0.e i : K) = m / m' := by
    intro i
    have hs : (Pi.single i 1 : Fin c0.r → ℤ) ∈ AddSubgroup.closure (c0.Q : Set (Fin c0.r → ℤ)) := by
      rw [c0.gen]; trivial
    obtain ⟨b, hb, b', hb', hbb⟩ := exists_sub_eq_of_mem_closure hs
    refine ⟨_, hmono b hb, _, hmono b' hb', ?_⟩
    rw [← laurentMonomial_single c0.e i, hbb, laurentMonomial_sub, Units.val_div_eq_div_val]
  let ε : (Fin c0.r ⊕ Fin c0.c ⊕ Fin c0.d) → Bool := Sum.elim (fun _ => true) (fun _ => false)
  let x : (Fin c0.r ⊕ Fin c0.c ⊕ Fin c0.d) → K := Sum.elim (fun i => (c0.e i : K)) (Sum.elim c0.y c0.W)
  have hx : ∀ i, if ε i then ∃ m ∈ Desingularization.LogRegularModels.monomials π' R, ∃ m' ∈ Desingularization.LogRegularModels.monomials π' R, x i = m / m' else x i ∈ R := by
    rintro (i | i | i)
    · simpa [ε, x] using he i
    · simpa [ε, x] using hy i
    · simpa [ε, x] using hWm i
  have htr : Algebra.trdeg k K = (Fintype.card (Fin c0.r ⊕ Fin c0.c ⊕ Fin c0.d) : ℕ) := by
    rw [c0.dim]; simp [Fintype.card_sum, add_assoc]
  have hmat : (Matrix.of fun i l => coeff (Finsupp.single (a l) 1)
      (if ε i then C (x i)⁻¹ * τ (x i) else τ (x i))) =
      Matrix.of fun i l => coeff (Finsupp.single (a l) 1)
        (Sum.elim (fun i => C ((c0.e i : K)⁻¹) * (composeList [c.tor, q]).τ (c0.e i))
          (Sum.elim (fun i => (composeList [c.tor, q]).τ (c0.y i)) (fun i => (composeList [c.tor, q]).τ (c0.W i))) i) := by
    ext i l
    rcases i with i | i | i <;> simp [ε, x, hτ]
  refine hSubm π' R (composeList [c.tor, q]) τ x ε a hRpt hgood' (h1.trans rad_subset) h2 hτ hτm hkτ hcoef htr hx ?_
  rw [hmat]
  exact isUnitIn_mono hd.1 hdet

end Desingularization.SemistableReduction.BallFamilies.ChainLiftsToEquivariant
