import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.ConeFaces.ToricNormalityDefs
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.NonUnitExponents
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.ReducedMonomialExpansion
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.QuotientMonomialIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.QuotientIsDomain
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.RegularityOfEtaleQuotient
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.MonomialFreeLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.ConeFaces.SaturatedModuloNegBasis
import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.ConeFaces.ValuationFractionField
import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.ConeFaces.FaceSubmonoid
import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.ConeFaces.FarkasFace
import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.ConeFaces.AdjoinInvLaurentExpansion
import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.ConeFaces.MonomialValuationLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.ConeFaces.ColonIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.ConeFaces.RestrictExponents
import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.ConeFaces.WithTopValuationBounds
import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.ConeFaces.ShiftedExponent
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.LaurentExponents
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.ToroidalChartOfZariskiChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ToricChartProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.WittVectorInstances
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialAlgebraNormality
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.Denominators.ToricNormality Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.NonnegOrthant
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SaturatedMonomialChart (saturation)
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.AwayToricChart (laurentMonomial)
universe u

def ExistsMonomialValuation (k : Type u) [CommRing k] (p : ℕ) : Prop := ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (A : Subalgebra k K) {r : ℕ}
  (e : Fin r → Kˣ) (α : Fin r → ℤ), Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.SubalgebraToricChart p A (nonnegOrthant r) e α →
  ∀ 𝔭 : Ideal A, 𝔭.IsPrime → ∀ lam : (Fin r → ℤ) →+ ℤ,
    (∀ i, MemIdeal 𝔭 (e i : K) → 0 < lam (Pi.single i 1)) → (∀ i, ¬ MemIdeal 𝔭 (e i : K) → lam (Pi.single i 1) = 0) →
    ∃ w : AddValuation K (WithTop ℤ), (∀ a ∈ localizationAt A 𝔭, 0 ≤ w a) ∧ (∀ a, w (unitMonomial e a) = ((lam a : ℤ) : WithTop ℤ)) ∧
      ∀ (s : Finset (Fin r → ℤ)) (h : (Fin r → ℤ) → K), IsReducedMonomialExpansion (localizationAt A 𝔭) e (nonnegOrthant r) s h →
        w (∑ q ∈ s, unitMonomial e q * h q) = s.inf (fun q => ((lam q : ℤ) : WithTop ℤ))

def IntegralMemMonomialAlgebraLocally (k : Type u) [CommRing k] (p : ℕ) : Prop := ∀ (K K' : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K']
  [FaithfulSMul k K'] [Algebra K K'] [IsScalarTower k K K'] (A : Subalgebra k K) {r : ℕ} (e : Fin r → Kˣ)
  (α : Fin r → ℤ), Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.SubalgebraToricChart p A (nonnegOrthant r) e α →
  ∀ (l : ℕ) (v : Fin l → K'), AlgebraicIndependent K v → IntermediateField.adjoin K (Set.range v) = ⊤ →
  ∀ M0 : AddSubmonoid ((Fin r → ℤ) × (Fin l → ℤ)), M0.FG →
    (∀ i, ((Pi.single i 1 : Fin r → ℤ), (0 : Fin l → ℤ)) ∈ M0) →
  ∀ (P : Ideal (monomialSubalgebra A e v (saturation M0))), P.IsPrime → ∀ 𝔭 : Ideal A, 𝔭.IsPrime → Desingularization.LogResolution.ExistenceOfResolution.Denominators.ToricNormality.LiesOver (monomialSubalgebra A e v (saturation M0)) P 𝔭 →
  ∀ f : K', IsIntegral (monomialSubalgebra A e v (saturation M0)) f → ∀ (D : Finset (Fin l → ℤ)) (c : (Fin l → ℤ) → K),
    (∀ b, ∃ N : ℕ, unitMonomial e (N • α) * c b ∈ A) → f = ∑ b ∈ D, algebraMap K K' (c b) * laurentMonomial v b →
    ∃ s : A, s ∉ 𝔭 ∧ algebraMap K K' (s : K) * f ∈ monomialSubalgebra A e v (saturation M0)

def MonomialAlgebraIntegrallyClosed (k : Type u) [CommRing k] (p : ℕ) : Prop := ∀ (K K' : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K']
  [FaithfulSMul k K'] [Algebra K K'] [IsScalarTower k K K'] (A : Subalgebra k K) {r : ℕ} (e : Fin r → Kˣ)
  (α : Fin r → ℤ), Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.SubalgebraToricChart p A (nonnegOrthant r) e α →
  ∀ (l : ℕ) (v : Fin l → K'), AlgebraicIndependent K v → IntermediateField.adjoin K (Set.range v) = ⊤ →
  ∀ M0 : AddSubmonoid ((Fin r → ℤ) × (Fin l → ℤ)), M0.FG →
    (∀ i, ((Pi.single i 1 : Fin r → ℤ), (0 : Fin l → ℤ)) ∈ M0) →
  ∀ x : K', IsIntegral (monomialSubalgebra A e v (saturation M0)) x → x ∈ monomialSubalgebra A e v (saturation M0)

section
variable {k : Type u} [CommRing k] [IsLocalRing k] {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p] {red : k →+* κ}
  {ee mt : ℕ} {sb : Fin ee → k} {t : Fin mt → k} {ph : k →+* k}

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.UnitFace in
theorem exists_isMonomialValuation (hM : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricChartMonomialProperties k) (hW0 : FrobeniusLiftBase k p κ red sb t ph) (hpu : ¬ IsUnit (p : k))
    {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {A : Subalgebra k K} {r : ℕ} {Q : AddSubmonoid (Fin r → ℤ)}
    {e : Fin r → Kˣ} {α : Fin r → ℤ} (T : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.SubalgebraToricChart p A Q e α) {R : Subalgebra k K} (hR : R ∈ spec A) (lam : (Fin r → ℤ) →+ ℤ)
    (h0 : ∀ q ∈ Q, 0 ≤ lam q) (hU : ∀ q ∈ Q, IsUnitIn R (unitMonomial e q) → lam q = 0)
    (hN : ∀ q ∈ Q, unitMonomial e q ∈ nonUnitsIn R → 0 < lam q) : ∃ v, IsMonomialValuation R e Q lam v := by
  obtain ⟨ha, hb, -⟩ := hM p κ red ee mt sb t ph hW0 K A Q e α hpu T R hR
  obtain ⟨v, hv, htop, hexp⟩ := hb lam h0 hU hN
  obtain ⟨P, hP, rfl⟩ := hR
  have hnn : ∀ f ∈ localizationAt A P, 0 ≤ v f := by
    intro f hf
    by_cases hf0 : f = 0
    · rw [(htop f hf).2 hf0]; exact le_top
    obtain ⟨s, h, hE, rfl⟩ := ha f hf hf0
    rw [hexp s h hE]
    exact Finset.le_inf (fun q hq => WithTop.coe_nonneg.2 (h0 q (hE.1 hq)))
  have hmono : ∀ m ∈ Q, v (unitMonomial e m) = lam m := by
    intro m hm
    have hE : IsReducedMonomialExpansion (localizationAt A P) e Q {m} (fun _ => 1) := by
      refine ⟨by simpa using hm, ?_, ?_⟩
      · intro q hq q' hq' _; simp at hq hq'; rw [hq, hq']
      · intro q _; exact ⟨(localizationAt A P).one_mem, one_notMem_nonunitMonomialIdeal_localizationAt hP e Q⟩
    have := hexp {m} (fun _ => 1) hE
    simpa using this
  exact ⟨v, ⟨fun f hf g hg => (hv f hf g hg).1, fun f hf g hg => (hv f hf g hg).2, htop, hnn, hmono, hexp⟩⟩

open Desingularization.LogResolution.ExistenceOfResolution.Denominators.ToricNormality.MonomialLocalization in
theorem existsMonomialValuation_of_toricChartMonomialProperties (hM : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricChartMonomialProperties k) (hW0 : FrobeniusLiftBase k p κ red sb t ph) (hpu : ¬ IsUnit (p : k)) : ExistsMonomialValuation k p := by
  have hV := valuationExtendsToFractionField.{u}
  intro K _ _ _ A r e α hA T P hP lam h1 h2
  have hRs : localizationAt A P ∈ spec A := ⟨P, hP, rfl⟩
  have heA : ∀ q ∈ nonnegOrthant r, unitMonomial e q ∈ A := fun q hq => T.emem q hq
  have heR : ∀ q ∈ nonnegOrthant r, unitMonomial e q ∈ localizationAt A P := fun q hq => Desingularization.LogResolution.ExistenceOfResolution.Denominators.ToricNormality.MonomialLocalization.le_localizationAt A P (heA q hq)
  have hsingle : ∀ i, (Pi.single i 1 : Fin r → ℤ) ∈ nonnegOrthant r := fun i j => by
    by_cases h : j = i
    · subst h; simp
    · simp [h]
  have hei : ∀ i, (e i : K) ∈ A := fun i => by
    have := heA _ (hsingle i); rwa [Desingularization.LogResolution.ExistenceOfResolution.Denominators.ToricNormality.MonomialLocalization.unitMonomial_single] at this
  have hlam0 : ∀ i, 0 ≤ lam (Pi.single i 1) := fun i => by
    by_cases h : MemIdeal P (e i : K)
    · exact (h1 i h).le
    · exact (h2 i h).ge
  have h0 : ∀ q ∈ nonnegOrthant r, 0 ≤ lam q := fun q hq => by
    rw [addMonoidHom_apply_eq_sum_mul_single]; exact Finset.sum_nonneg fun i _ => mul_nonneg (hq i) (hlam0 i)
  have hU : ∀ q ∈ nonnegOrthant r, IsUnitIn (localizationAt A P) (unitMonomial e q) → lam q = 0 := by
    intro q hq hu
    by_contra hne
    rw [addMonoidHom_apply_eq_sum_mul_single] at hne
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have hqi : 0 < q i := lt_of_le_of_ne (hq i) (fun h => hi (by rw [← h, zero_mul]))
    have hin : MemIdeal P (e i : K) := by
      by_contra hn; exact hi (by rw [h2 i hn, mul_zero])
    apply not_isUnitIn_localizationAt_of_memIdeal hP hin
    have hq' : q - Pi.single i 1 ∈ nonnegOrthant r := fun j => by
      by_cases h : j = i
      · subst h; simp; omega
      · simp [h, hq j]
    have hsplit : unitMonomial e q = (e i : K) * unitMonomial e (q - Pi.single i 1) := by
      rw [← Desingularization.LogResolution.ExistenceOfResolution.Denominators.ToricNormality.MonomialLocalization.unitMonomial_single, ← Desingularization.LogResolution.ExistenceOfResolution.Denominators.ToricNormality.MonomialLocalization.unitMonomial_add]; congr 1; abel
    refine ⟨Desingularization.LogResolution.ExistenceOfResolution.Denominators.ToricNormality.MonomialLocalization.le_localizationAt A P (hei i), Units.ne_zero _, ?_⟩
    have hne0 : unitMonomial e (q - Pi.single i 1) ≠ 0 := Units.ne_zero _
    have : (e i : K)⁻¹ = unitMonomial e (q - Pi.single i 1) * (unitMonomial e q)⁻¹ := by
      rw [hsplit, mul_inv, ← mul_assoc, mul_comm _ (e i : K)⁻¹, mul_assoc, mul_inv_cancel₀ hne0, mul_one]
    rw [this]; exact (localizationAt A P).mul_mem (heR _ hq') hu.2.2
  have hN : ∀ q ∈ nonnegOrthant r, unitMonomial e q ∈ nonUnitsIn (localizationAt A P) → 0 < lam q := by
    intro q hq hn
    rcases (h0 q hq).lt_or_eq with h | h
    · exact h
    exfalso; apply hn.2
    apply isUnitIn_unitMonomial e hq
    intro i hi
    have hli : lam (Pi.single i 1) = 0 := by
      rw [addMonoidHom_apply_eq_sum_mul_single] at h
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_nonneg (hq j) (hlam0 j))).1 h.symm i
        (Finset.mem_univ _)
      rcases mul_eq_zero.1 this with h' | h'
      · omega
      · exact h'
    have hn' : ¬ MemIdeal P (e i : K) := fun hin => by have := h1 i hin; omega
    have hnot : (⟨e i, hei i⟩ : A) ∉ P := fun hm => hn' ⟨hei i, hm⟩
    exact isUnitIn_localizationAt_of_not_mem hnot
  obtain ⟨vv, hv⟩ := exists_isMonomialValuation hM hW0 hpu T hRs lam h0 hU hN
  obtain ⟨w, hw⟩ := hV K (localizationAt A P).toSubring (fun x => by
      obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hA.2.1 x
      exact ⟨a, Desingularization.LogResolution.ExistenceOfResolution.Denominators.ToricNormality.MonomialLocalization.le_localizationAt A P ha, b, Desingularization.LogResolution.ExistenceOfResolution.Denominators.ToricNormality.MonomialLocalization.le_localizationAt A P hb, hb0, rfl⟩)
    vv (fun f hf g hg => ⟨hv.mul f hf g hg, hv.add f hf g hg⟩) hv.top
  have hwpos : ∀ q ∈ nonnegOrthant r, w (unitMonomial e q) = lam q := fun q hq => by
    rw [hw _ (heR q hq)]; exact hv.mono q hq
  refine ⟨w, fun a ha => by rw [hw a ha]; exact hv.nonneg a ha, fun a => ?_, fun s h hE => ?_⟩
  · set ap : Fin r → ℤ := fun i => max (a i) 0 with hapd
    set an : Fin r → ℤ := fun i => max (-a i) 0 with hand
    have hap : ap ∈ nonnegOrthant r := fun i => le_max_right _ _
    have han : an ∈ nonnegOrthant r := fun i => le_max_right _ _
    have hsum : ap = a + an := by
      ext i; simp only [hapd, hand, Pi.add_apply]; omega
    have h3 : w (unitMonomial e ap) = w (unitMonomial e a) + w (unitMonomial e an) := by rw [hsum, Desingularization.LogResolution.ExistenceOfResolution.Denominators.ToricNormality.MonomialLocalization.unitMonomial_add, AddValuation.map_mul]
    rw [hwpos ap hap, hwpos an han] at h3
    have hlam : lam ap = lam a + lam an := by rw [hsum, map_add]
    have hfin : w (unitMonomial e a) ≠ ⊤ := by
      rw [Ne, AddValuation.top_iff]; exact Units.ne_zero _
    obtain ⟨z, hz⟩ := WithTop.ne_top_iff_exists.1 hfin
    rw [← hz] at h3 ⊢
    rw [hlam] at h3
    norm_cast at h3 ⊢
    omega
  · have hmem : (∑ q ∈ s, unitMonomial e q * h q) ∈ localizationAt A P :=
      Subalgebra.sum_mem _ fun q hq => (localizationAt A P).mul_mem (heR q (hE.1 hq)) (hE.2.2 q hq).1
    rw [hw _ hmem]; exact hv.exp s h hE

open Desingularization.LogResolution.ExistenceOfResolution.Denominators.ToricNormality.MonomialSubalgebra in
theorem integralMemMonomialAlgebraLocally_of_toricChart (hTM : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricChartMonomialProperties k) (hW0 : FrobeniusLiftBase k p κ red sb t ph) (hpu : ¬ IsUnit (p : k)) : IntegralMemMonomialAlgebraLocally k p := by
  have hG := existsGaussValuationExtension.{u}; have hI := valuationNonnegOfIsIntegral k; have hD : FarkasFaceMultipleMem := @farkasFaceMultipleMem; have hVL := existsMonomialValuation_of_toricChartMonomialProperties hTM hW0 hpu
  have hF := negBasisNotMemFaceSubmonoid k; have hS : IsSaturatedModuloNegBasis := @isSaturatedModuloNegBasis; have hM := monomialMulLocallyMem k
  intro K K' _ _ _ _ _ _ _ _ A r e α hch T l v hv hadj M0 hM0 hM0e P hP 𝔭 h𝔭 hU f hfint D c hc hf
  have heA : ∀ i, (e i : K) ∈ A := fun i => by
    have h := T.emem (Pi.single i 1) (fun j => by
      by_cases hj : j = i
      · subst hj; simp
      · simp [hj])
    rwa [MonomialSubalgebra.unitMonomial_single] at h
  have hAB : ∀ a : A, algebraMap K K' (a : K) ∈ monomialSubalgebra A e v (saturation M0) := fun a => algebraMap_mem_monomialSubalgebra A e v _ a.2
  have hAR : ∀ a ∈ A, a ∈ localizationAt A 𝔭 := fun a ha => Algebra.subset_adjoin (Or.inl ha)
  obtain ⟨m, g, hg⟩ := exists_closure_range_eq_addNegBasisSubmonoid M0 hM0 {i | ¬ MemIdeal 𝔭 (e i : K)}
  have key : ∀ b ∈ D, ∀ (N : ℕ) (s : Finset (Fin r → ℤ)) (h : (Fin r → ℤ) → K), IsReducedMonomialExpansion (localizationAt A 𝔭) e (nonnegOrthant r) s h →
      unitMonomial e (N • α) * c b = ∑ q ∈ s, unitMonomial e q * h q → ∀ q ∈ s,
      ∃ N' : ℕ, 0 < N' ∧ N' • ((q - N • α, b) : (Fin r → ℤ) × (Fin l → ℤ)) ∈ addNegBasisSubmonoid M0 {i | ¬ MemIdeal 𝔭 (e i : K)} := by
    intro b hb N s h hE hexp q hq
    rw [← hg]
    refine hD g _ ?_
    rw [hg]
    intro lam h1 h2 h3
    have hpos : ∀ i, MemIdeal 𝔭 (e i : K) → 0 < (lam.comp (AddMonoidHom.inl _ _)) (Pi.single i 1) := by
      intro i hi
      refine h3 _ (le_sup_left (a := M0) (hM0e i)) ?_
      have := hF K K' A e v M0 heA hM0e P hP 𝔭 h𝔭 hU i hi
      simpa using this
    have hzero : ∀ i, ¬ MemIdeal 𝔭 (e i : K) → (lam.comp (AddMonoidHom.inl _ _)) (Pi.single i 1) = 0 := by
      intro i hi
      refine h2 _ (le_sup_left (a := M0) (hM0e i)) ?_
      have : ((-(Pi.single i 1 : Fin r → ℤ)), (0 : Fin l → ℤ)) ∈ addNegBasisSubmonoid M0 {i | ¬ MemIdeal 𝔭 (e i : K)} :=
        le_sup_right (a := M0) (AddSubmonoid.subset_closure ⟨i, hi, rfl⟩)
      simpa using this
    obtain ⟨w, hw, hwe, hwexp⟩ := hVL K A e α hch T 𝔭 h𝔭 _ hpos hzero
    obtain ⟨ν, hν⟩ := hG K K' v hv hadj w (fun j => lam (0, Pi.single j 1))
    have hνB := valuation_nonneg_of_mem_monomialSubalgebra_saturation A e v M0 w (fun a ha => hw a (hAR a ha)) lam (fun a => hwe a)
      (fun q hq => h1 q (le_sup_left (a := M0) hq)) ν hν
    have hνf := hI K' _ ν hνB f hfint
    rw [hf] at hνf
    exact addMonoidHom_sub_nsmul_nonneg_of_valuation_nonneg (localizationAt A 𝔭) e v α lam w (fun a => hwe a) (fun s h hE => hwexp s h hE) ν hν D c hνf hb N s h hE
      hexp q hq
  have hterm : ∀ b ∈ D, HasDenominatorOutsidePrime A (monomialSubalgebra A e v (saturation M0)) 𝔭 (algebraMap K K' (c b) * laurentMonomial v b) := by
    intro b hb
    by_cases hcb : c b = 0
    · rw [hcb, map_zero, zero_mul]; exact hasDenominatorOutsidePrime_zero A _ 𝔭 h𝔭
    obtain ⟨N, hN⟩ := hc b
    have hne : unitMonomial e (N • α) * c b ≠ 0 := mul_ne_zero (Desingularization.LogResolution.ExistenceOfResolution.Denominators.ToricNormality.MonomialSubalgebra.unitMonomial_ne_zero e _) hcb
    obtain ⟨s, h, hE, hexp⟩ := (hTM p κ red ee mt sb t ph hW0 K A (nonnegOrthant r) e α hpu T (localizationAt A 𝔭) ⟨𝔭, h𝔭, rfl⟩).1 _ (hAR _ hN) hne
    have hcb' : c b = ∑ q ∈ s, h q * unitMonomial e (q - N • α) := by
      refine mul_left_cancel₀ (Desingularization.LogResolution.ExistenceOfResolution.Denominators.ToricNormality.MonomialSubalgebra.unitMonomial_ne_zero e (N • α)) ?_
      rw [hexp, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [← unitMonomial_sub_mul e q (N • α)]; ring
    rw [hcb', map_sum, Finset.sum_mul]
    refine hasDenominatorOutsidePrime_sum A _ 𝔭 h𝔭 hAB s _ fun q hq => ?_
    obtain ⟨N', hN', hmem⟩ := key b hb N s h hE hexp q hq
    obtain ⟨z, hz, hzs⟩ := hS M0 {i | ¬ MemIdeal 𝔭 (e i : K)} hM0e _ N' hN' hmem
    have hzs' : (q - N • α - z, b) ∈ saturation M0 := by simpa using hzs
    have hzU : ∀ i, z i ≠ 0 → ¬ MemIdeal 𝔭 (e i : K) := by
      intro i hzi hin
      exact hzi (hz i (fun h' => h' hin))
    obtain ⟨s', hs', hmem'⟩ := hM K K' A e v M0 heA 𝔭 h𝔭 (q - N • α) z b hzU hzs' (h q) (hE.2.2 q hq).1
    refine ⟨s', hs', ?_⟩
    have : algebraMap K K' ((s' : K) * h q * unitMonomial e (q - N • α)) * laurentMonomial v b =
        algebraMap K K' (s' : K) * (algebraMap K K' (h q * unitMonomial e (q - N • α)) * laurentMonomial v b) := by
      rw [mul_assoc (s' : K), map_mul, mul_assoc]
    rw [← this]; exact hmem'
  obtain ⟨s, hs, hsf⟩ := hasDenominatorOutsidePrime_sum A _ 𝔭 h𝔭 hAB D _ hterm
  exact ⟨s, hs, hf ▸ hsf⟩

omit [IsLocalRing k] [Fact p.Prime] in
theorem monomialAlgebraIntegrallyClosed_of_integralMemLocally (hCL : IntegralMemMonomialAlgebraLocally k p) : MonomialAlgebraIntegrallyClosed k p := by
  have hLE := adjoinInvLaurentExpansionOfMem k
  intro K K' _ _ _ _ _ _ _ _ A r e α hA T l v hv hadj M0 hM0 hM0e x hx
  classical
  set B := monomialSubalgebra A e v (saturation M0) with hBdef
  have hQA : ∀ a ∈ nonnegOrthant r, unitMonomial e a ∈ A := fun a ha => T.emem a ha
  set g := unitMonomial e α with hgdef
  have hgA : g ∈ A := hQA α T.αint.1
  have hg0 : g ≠ 0 := UnitMonomials.unitMonomial_ne_zero e α
  have hv0 : ∀ i, v i ≠ 0 := fun i => hv.ne_zero i
  set t : Fin l → K'ˣ := fun i => Units.mk0 (v i) (hv0 i) with htdef
  have htv : (fun i => (t i : K')) = v := by funext i; simp [htdef]
  set L := Algebra.adjoin k ((mapToExtensionField (K' := K') A : Set K') ∪ {(algebraMap K K' g)⁻¹} ∪
      Set.range (fun i => (t i : K')) ∪ Set.range (fun i => ((t i)⁻¹ : K'ˣ) : Fin l → K')) with hLdef
  have hAL : ∀ a ∈ A, algebraMap K K' a ∈ L := fun a ha =>
    Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl ⟨a, ha, rfl⟩)))
  have hgi : (algebraMap K K' g)⁻¹ ∈ L := Algebra.subset_adjoin (Or.inl (Or.inl (Or.inr rfl)))
  have htH : ∀ i, t i ∈ UnitMonomials.unitSubgroup L := fun i =>
    ⟨Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, rfl⟩)), Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)⟩
  have heH : ∀ i, Units.map (algebraMap K K').toMonoidHom (e i) ∈ UnitMonomials.unitSubgroup L := by
    intro i
    have hs : (Pi.single i 1 : Fin r → ℤ) ∈ nonnegOrthant r := fun j => by
      by_cases hj : j = i
      · subst hj; simp
      · simp [hj]
    have hsub := UnitMonomials.sub_single_mem_nonnegOrthant_of_isInterior (nonnegOrthant r) rfl α T.αint i
    have he1 : unitMonomial e (Pi.single i 1) = (e i : K) := by
      unfold unitMonomial
      rw [Finset.prod_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, zpow_zero]) (by simp)]
      simp
    have hprod : unitMonomial e (α - Pi.single i 1) * (e i : K) = g := by
      rw [← he1, ← UnitMonomials.unitMonomial_add, sub_add_cancel]
    have hei0 : (e i : K) ≠ 0 := Units.ne_zero _
    refine ⟨?_, ?_⟩
    · show algebraMap K K' (e i : K) ∈ L
      rw [← he1]; exact hAL _ (hQA _ hs)
    · show ((Units.map (algebraMap K K').toMonoidHom (e i))⁻¹ : K'ˣ).val ∈ L
      rw [← map_inv, Units.coe_map, Units.val_inv_eq_inv_val]
      have hinv : (e i : K)⁻¹ = unitMonomial e (α - Pi.single i 1) * g⁻¹ := by
        rw [← hprod, mul_inv, ← mul_assoc, mul_inv_cancel₀ (UnitMonomials.unitMonomial_ne_zero _ _), one_mul]
      show algebraMap K K' ((e i : K)⁻¹) ∈ L
      rw [hinv, map_mul, map_inv₀]
      exact L.mul_mem (hAL _ (hQA _ hsub)) hgi
  have hE : ∀ a, algebraMap K K' (unitMonomial e a) ∈ L := by
    intro a
    have h : (Units.map (algebraMap K K').toMonoidHom (∏ i, e i ^ a i)) ∈ UnitMonomials.unitSubgroup L := by
      rw [map_prod]
      exact Subgroup.prod_mem _ (fun i _ => by rw [map_zpow]; exact Subgroup.zpow_mem _ (heH i) _)
    exact h.1
  have hvm : ∀ b, laurentMonomial v b ∈ L := by
    intro b
    have h := (Subgroup.prod_mem _ (fun j _ => Subgroup.zpow_mem _ (htH j) (b j)) :
      (∏ j, t j ^ b j) ∈ UnitMonomials.unitSubgroup L).1
    rw [Units.coe_prod] at h
    simpa [laurentMonomial, htdef, Units.val_zpow_eq_zpow_val] using h
  have hBL : B ≤ L := by
    refine Algebra.adjoin_le ?_
    rintro y (hy | ⟨q, hq, rfl⟩)
    · exact Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl hy)))
    · exact L.mul_mem (hE q.1) (hvm q.2)
  have hxL : IsIntegral L x := by
    obtain ⟨P, hPm, hPe⟩ := hx
    refine ⟨P.map (Subalgebra.inclusion hBL), hPm.map _, ?_⟩
    rw [Polynomial.eval₂_map]; exact hPe
  have hxL' : x ∈ L := laurentLocalizationIntegrallyClosed k K K' t (by rw [htv]; exact hv) (by rw [htv]; exact hadj) A
    hA.2.2 hA.2.1 g hgA hg0 x hxL
  obtain ⟨D, c, hc, hxeq⟩ := hLE K K' A g hgA t x hxL'
  rw [htv] at hxeq
  have hc' : ∀ b, ∃ N : ℕ, unitMonomial e (N • α) * c b ∈ A := fun b => by
    obtain ⟨N, hN⟩ := hc b
    exact ⟨N, by rw [UnitMonomials.unitMonomial_nsmul]; exact hN⟩
  by_contra hxB
  have hJ : UnitMonomials.colonIdeal B x ≠ ⊤ := by
    intro h
    have h1 : (1 : B) ∈ UnitMonomials.colonIdeal B x := h ▸ Submodule.mem_top
    have h2 : ((1 : B) : K') * x ∈ B := h1
    rw [OneMemClass.coe_one, one_mul] at h2
    exact hxB h2
  obtain ⟨P, hPmax, hJP⟩ := Ideal.exists_le_maximal _ hJ
  have hPp := hPmax.isPrime
  have hAB : ∀ a : A, algebraMap K K' (a : K) ∈ B := fun a => Algebra.subset_adjoin (Or.inl ⟨a, a.2, rfl⟩)
  let φ : A →+* B := ((algebraMap K K').comp A.val.toRingHom).codRestrict B hAB
  have h𝔭 : (P.comap φ).IsPrime := Ideal.comap_isPrime φ P
  have hU : Desingularization.LogResolution.ExistenceOfResolution.Denominators.ToricNormality.LiesOver B P (P.comap φ) := fun a => ⟨fun h => ⟨hAB a, h⟩, fun ⟨_, h⟩ => h⟩
  obtain ⟨s, hs, hsx⟩ := hCL K K' A e α hA T l v hv hadj M0 hM0 hM0e P hPp (P.comap φ) h𝔭 hU
    x hx D c hc' hxeq
  apply hs
  show φ s ∈ P
  apply hJP
  show ((φ s : B) : K') * x ∈ B
  exact hsx

end

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']
open Desingularization.LogResolution.ExistenceOfResolution.Denominators.ToricNormality.ExponentRestriction

theorem laurentMonomial_eq_unitMonomial_mul_laurentMonomial {p : ℕ} {π : IdealSheaf k K} {U : PointSpace k K} (c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p π U) {l r : ℕ} (v : Fin l → K')
    (ex : Fin r → Fin c.n) (hinj : Function.Injective ex) (e : Fin r → Kˣ)
    (he : ∀ j, (e j : K) = ((c.xA (ex j) : c.A) : K))
    (q : (Fin c.n → ℤ) × (Fin l → ℤ)) (hq : ∀ i, (¬ ∃ j, ex j = i) → q.1 i = 0) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SaturatedMonomialAlgebra.laurentMonomial c v q = algebraMap K K' (unitMonomial e (q.1 ∘ ex)) * laurentMonomial v q.2 := by
  unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SaturatedMonomialAlgebra.laurentMonomial
  congr 1
  unfold unitMonomial Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.StableNormOnToricChart.coordinateMonomial
  rw [Units.coe_prod, map_prod]
  symm
  apply Fintype.prod_of_injective ex hinj
  · intro i hi; rw [hq i hi, zpow_zero]
  · intro j; simp [Units.val_zpow_eq_zpow_val, map_zpow₀, he]

theorem saturatedMonomialAlgebra_eq_monomialSubalgebra {p : ℕ} {π : IdealSheaf k K} {U : PointSpace k K} (c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p π U) {l r : ℕ} (v : Fin l → K')
    (M0 : AddSubmonoid ((Fin c.n → ℤ) × (Fin l → ℤ))) (ex : Fin r → Fin c.n) (hinj : Function.Injective ex)
    (hsurj : ∀ i ∈ c.C.xs, ∃ j, ex j = i) (e : Fin r → Kˣ)
    (he : ∀ j, (e j : K) = ((c.xA (ex j) : c.A) : K))
    (hz : ∀ q ∈ M0, ∀ i, i ∉ c.C.xs → q.1 i = 0) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SaturatedMonomialAlgebra.saturatedMonomialAlgebra c v M0 = monomialSubalgebra c.A e v (saturation (M0.map (restrictExponentsHom ex))) := by
  have hz' := eq_zero_of_mem_saturation_of_not_mem M0 c.C.xs hz
  have key : ∀ q ∈ saturation M0, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SaturatedMonomialAlgebra.laurentMonomial c v q =
      algebraMap K K' (unitMonomial e (restrictExponentsHom ex q).1) * laurentMonomial v (restrictExponentsHom ex q).2 := fun q hq =>
    laurentMonomial_eq_unitMonomial_mul_laurentMonomial c v ex hinj e he q (fun i hi => hz' q hq i (fun hx => hi (hsurj i hx)))
  have hS : {f | ∃ q ∈ saturation M0, f = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SaturatedMonomialAlgebra.laurentMonomial c v q} =
      {f | ∃ q ∈ saturation (M0.map (restrictExponentsHom ex)), f = algebraMap K K' (unitMonomial e q.1) * laurentMonomial v q.2} := by
    ext f
    constructor
    · rintro ⟨q, hq, rfl⟩; exact ⟨restrictExponentsHom ex q, restrictExponentsHom_mem_saturation_map M0 ex q hq, key q hq⟩
    · rintro ⟨q', hq', rfl⟩
      obtain ⟨q, hq, rfl⟩ := exists_mem_saturation_restrictExponentsHom_eq M0 c.C.xs ex hinj hsurj hz q' hq'
      exact ⟨q, hq, (key q hq).symm⟩
  unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SaturatedMonomialAlgebra.saturatedMonomialAlgebra monomialSubalgebra
  rw [hS]
end

section
variable {k : Type u} [CommRing k] [IsLocalRing k] {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p] {red : k →+* κ}
  {ee mt : ℕ} {sb : Fin ee → k} {t : Fin mt → k} {ph : k →+* k}
open Desingularization.LogResolution.ExistenceOfResolution.Denominators.ToricNormality.ExponentRestriction

theorem monomialChartIntegrallyClosed_of_toroidalChartOfZariskiChart (hW0 : FrobeniusLiftBase k p κ red sb t ph) (hTM : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricChartMonomialProperties k)
    (hZ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.ToroidalChartOfZariskiChart k p κ red sb t ph) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SaturatedMonomialAlgebra.MonomialChartIntegrallyClosed k := by
  intro K K' _ _ _ _ _ _ _ _ q F₀ l v hq _ hind hadj c M0 hfg hz hunit x hx
  have hqp : q = p := by
    by_contra hne
    exact F₀.p_nonunit (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.isUnit_natCast_of_prime_ne hW0 F₀.p F₀.p_prime (hq ▸ hne))
  subst hqp
  have hN := monomialAlgebraIntegrallyClosed_of_integralMemLocally (integralMemMonomialAlgebraLocally_of_toricChart hTM hW0 hW0.p_mem_maximalIdeal)
  let ex : Fin c.C.xs.card → Fin c.n := fun j => c.C.xs.orderEmbOfFin rfl j
  have hinj : Function.Injective ex := (c.C.xs.orderEmbOfFin rfl).injective
  have hin : ∀ j, ex j ∈ c.C.xs := fun j => c.C.xs.orderEmbOfFin_mem rfl j
  have hsurj : ∀ i ∈ c.C.xs, ∃ j, ex j = i := by
    intro i hi
    have : i ∈ Set.range (c.C.xs.orderEmbOfFin rfl) := by rw [Finset.range_orderEmbOfFin]; exact hi
    exact this
  let e : Fin c.C.xs.card → Kˣ := fun j => Units.mk0 _ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SaturatedMonomialAlgebra.coordinate_ne_zero F₀ c (hin j))
  obtain ⟨T, -⟩ := hZ hW0 K F₀.π F₀.X c c.C.xs.card ex e hinj hin hsurj (fun j => rfl)
  have heq := saturatedMonomialAlgebra_eq_monomialSubalgebra c v M0 ex hinj hsurj e (fun j => rfl) hz
  have hunit' : ∀ i, ((Pi.single i 1 : Fin c.C.xs.card → ℤ), (0 : Fin l → ℤ)) ∈ M0.map (restrictExponentsHom ex) := by
    intro i
    refine ⟨((Pi.single (ex i) 1 : Fin c.n → ℤ), (0 : Fin l → ℤ)), hunit _ (hin i), ?_⟩
    refine Prod.ext (funext fun j => ?_) rfl
    simp [Pi.single_apply, hinj.eq_iff]
  rw [heq] at hx ⊢
  exact hN K K' c.A e _ c.chart T l v hind hadj _ (hfg.map _) hunit' x hx

theorem monomialChartIntegrallyClosed_of_toricChartMonomialProperties (hW0 : FrobeniusLiftBase k p κ red sb t ph) (hTM : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricChartMonomialProperties k) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SaturatedMonomialAlgebra.MonomialChartIntegrallyClosed k :=
  monomialChartIntegrallyClosed_of_toroidalChartOfZariskiChart hW0 hTM (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.toroidalChartOfZariskiChart k p κ red sb t ph)
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialAlgebraNormality
