import Desingularization.FunctorialResolution.AdicRegularityDescent.NormalizedBlowup.IntegralRelations
import Desingularization.FunctorialResolution.AdicRegularityDescent.NormalizedBlowup.IntegralSandwich
import Desingularization.FunctorialResolution.SncCharts.BranchCountRegularity.BranchCountRegularity
import Desingularization.FunctorialResolution.SncCharts.ChartTransfer.BijectiveTransfer
import Desingularization.FunctorialResolution.SncCharts.Definitions
import Desingularization.FunctorialResolution.SncCharts.RingEquivInvariance
import Desingularization.SemistableReduction.FunctionFieldModels.IntegrallyClosedOfRegular
namespace Desingularization.FunctorialResolution.SncCharts.ChartTransfer.RingEquivalences
universe u

open IsLocalRing nonZeroDivisors

section

theorem _root_.Desingularization.FunctorialResolution.SncCharts.ChartTransfer.isSimpleNormalCrossing_of_ringEquiv {R R' : Type u} [CommRing R] [IsLocalRing R] [CommRing R'] [IsLocalRing R']
    (e : R ≃+* R') (x : R) (y : R') (hxy : e x = y) (h : _root_.Desingularization.FunctorialResolution.SncCharts.IsSimpleNormalCrossing R (Ideal.span {x}) Fin.elim0) :
    _root_.Desingularization.FunctorialResolution.SncCharts.IsSimpleNormalCrossing R' (Ideal.span {y}) Fin.elim0 := by
  have h' := _root_.Desingularization.FunctorialResolution.SncCharts.isSimpleNormalCrossing_of_ringEquiv e _ _ h
  have h1 : (Ideal.span {x}).map (e : R →+* R') = Ideal.span {y} := by
    rw [Ideal.map_span, Set.image_singleton]; exact congrArg _ (congrArg _ hxy)
  have h2 : (fun l : Fin 0 => ((Fin.elim0 l : Ideal R)).map (e : R →+* R')) = (Fin.elim0 : Fin 0 → Ideal R') :=
    funext fun l => l.elim0
  rw [h1, h2] at h'
  exact h'

theorem _root_.Desingularization.FunctorialResolution.SncCharts.ChartTransfer.isRegularLocalRing_of_isSimpleNormalCrossing {R : Type u} [CommRing R] [IsLocalRing R] {I : Ideal R} {r : ℕ} {C : Fin r → Ideal R}
    (h : _root_.Desingularization.FunctorialResolution.SncCharts.IsSimpleNormalCrossing R I C) : IsRegularLocalRing R := by
  have := h.1
  obtain ⟨m, z, hz, hd, -⟩ := h.2
  exact _root_.Desingularization.FunctorialResolution.SncCharts.BranchCountRegularity.isRegularLocalRing_of_span_eq_maximalIdeal z hz hd

theorem _root_.Desingularization.FunctorialResolution.SncCharts.ChartTransfer.isSimpleNormalCrossing_comap_ringEquiv_iff {A B : Type u} [CommRing A] [CommRing B] (e : A ≃+* B) (Q : Ideal B) [Q.IsPrime] (x : A) :
    _root_.Desingularization.FunctorialResolution.SncCharts.IsSimpleNormalCrossing (Localization.AtPrime (Q.comap (e : A →+* B)))
        (Ideal.span {algebraMap A (Localization.AtPrime (Q.comap (e : A →+* B))) x}) Fin.elim0 ↔
      _root_.Desingularization.FunctorialResolution.SncCharts.IsSimpleNormalCrossing (Localization.AtPrime Q) (Ideal.span {algebraMap B (Localization.AtPrime Q) (e x)}) Fin.elim0 := by
  have H : (Q.comap (e : A →+* B)).primeCompl.map e.toMonoidHom = Q.primeCompl := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩; exact hx
    · intro hy
      refine ⟨e.symm y, ?_, by simp⟩
      change e.symm y ∉ Q.comap (e : A →+* B)
      rw [Ideal.mem_comap, RingHom.coe_coe, RingEquiv.apply_symm_apply]; exact hy
  let f : Localization.AtPrime (Q.comap (e : A →+* B)) ≃+* Localization.AtPrime Q :=
    IsLocalization.ringEquivOfRingEquiv (Localization.AtPrime (Q.comap (e : A →+* B))) (Localization.AtPrime Q) e H
  have hf : f (algebraMap A _ x) = algebraMap B _ (e x) := IsLocalization.ringEquivOfRingEquiv_eq H x
  refine ⟨_root_.Desingularization.FunctorialResolution.SncCharts.ChartTransfer.isSimpleNormalCrossing_of_ringEquiv f _ _ hf, _root_.Desingularization.FunctorialResolution.SncCharts.ChartTransfer.isSimpleNormalCrossing_of_ringEquiv f.symm _ _ ?_⟩
  rw [← hf]; exact f.symm_apply_apply _

theorem _root_.Desingularization.FunctorialResolution.SncCharts.ChartTransfer.isSimpleNormalCrossing_atPrime_congr {A : Type u} [CommRing A] {I I' : Ideal A} [I.IsPrime] [I'.IsPrime] (h : I = I') (x : A) :
    _root_.Desingularization.FunctorialResolution.SncCharts.IsSimpleNormalCrossing (Localization.AtPrime I) (Ideal.span {algebraMap A (Localization.AtPrime I) x}) Fin.elim0 ↔
      _root_.Desingularization.FunctorialResolution.SncCharts.IsSimpleNormalCrossing (Localization.AtPrime I') (Ideal.span {algebraMap A (Localization.AtPrime I') x}) Fin.elim0 := by
  subst h; rfl

variable {A : Type u} [CommRing A] [IsDomain A]

theorem _root_.Desingularization.FunctorialResolution.SncCharts.ChartTransfer.isSimpleNormalCrossing_of_integral_sandwich (R' R₂ N' : Subalgebra A (FractionRing A)) (Q : Ideal N') [Q.IsPrime] (t : A)
    (u v : FractionRing A) (hu : u ∈ N') (huQ : (⟨u, hu⟩ : N') ∉ Q) (huv : u * v = 1)
    (h1 : ∀ r ∈ R', ∃ n ∈ N', ∃ k : ℕ, r * u ^ k = n)
    (h2 : R₂ ≤ Algebra.adjoin A (insert u {z | IsIntegral R' z}))
    (hv : IsIntegral R' v) (h3 : ∀ n ∈ N', IsIntegral R₂ n)
    (hsnc : ∀ (𝔭 : Ideal R') [𝔭.IsPrime], algebraMap A R' t ∈ 𝔭 →
      _root_.Desingularization.FunctorialResolution.SncCharts.IsSimpleNormalCrossing (Localization.AtPrime 𝔭) (Ideal.span {algebraMap R' (Localization.AtPrime 𝔭) (algebraMap A R' t)}) Fin.elim0)
    (ht : algebraMap A N' t ∈ Q) :
    _root_.Desingularization.FunctorialResolution.SncCharts.IsSimpleNormalCrossing (Localization.AtPrime Q) (Ideal.span {algebraMap N' (Localization.AtPrime Q) (algebraMap A N' t)}) Fin.elim0 := by
  classical
  have : IsFractionRing N' (FractionRing A) := _root_.Desingularization.FunctorialResolution.AdicRegularityDescent.NormalizedBlowup.isFractionRing_subalgebra N' fun a => N'.algebraMap_mem a
  have : IsFractionRing R' (FractionRing A) := _root_.Desingularization.FunctorialResolution.AdicRegularityDescent.NormalizedBlowup.isFractionRing_subalgebra R' fun a => R'.algebraMap_mem a
  have hu0 : u ≠ 0 := left_ne_zero_of_mul_eq_one huv
  have hQc : Q.primeCompl ≤ N'⁰ := fun m hm =>
    mem_nonZeroDivisors_of_ne_zero fun h0 => hm (h0 ▸ Q.zero_mem)
  let S1 := Localization.subalgebra.ofField (FractionRing A) Q.primeCompl hQc
  have : IsLocalRing S1 := IsLocalization.AtPrime.isLocalRing S1 Q
  have memS1 : ∀ z, z ∈ S1 ↔ ∃ (a s : N') (_ : s ∈ Q.primeCompl),
      z = (a : FractionRing A) * (s : FractionRing A)⁻¹ := fun z => Iff.rfl
  have invS1 : ∀ m : N', m ∉ Q → (m : FractionRing A)⁻¹ ∈ S1 := fun m hm =>
    (memS1 _).2 ⟨1, m, hm, by simp⟩
  have N'S1 : ∀ n ∈ N', n ∈ S1 := fun n hn => (memS1 _).2 ⟨⟨n, hn⟩, 1, Q.primeCompl.one_mem, by simp⟩
  have R'S1 : ∀ r ∈ R', r ∈ S1 := by
    intro r hr
    obtain ⟨n, hn, k, hk⟩ := h1 r hr
    have hk' : (⟨u, hu⟩ : N') ^ k ∉ Q := fun h => huQ (Ideal.IsPrime.mem_of_pow_mem inferInstance k h)
    refine (memS1 _).2 ⟨⟨n, hn⟩, _, hk', ?_⟩
    simp only [SubmonoidClass.coe_pow]
    rw [← hk, mul_inv_cancel_right₀ (pow_ne_zero k hu0)]
  let incl : R' →+* S1 := (R'.val : R' →+* FractionRing A).codRestrict S1 fun r => R'S1 r r.2
  let 𝔭 := (maximalIdeal S1).comap incl
  have mem𝔭 : ∀ r : R', r ∈ 𝔭 ↔ ¬ IsUnit (incl r) := fun r => by
    simp only [𝔭, Ideal.mem_comap, mem_maximalIdeal, mem_nonunits_iff]
  have ht𝔭 : algebraMap A R' t ∈ 𝔭 := by
    have : incl (algebraMap A R' t) = algebraMap N' S1 (algebraMap A N' t) := Subtype.ext rfl
    rw [Ideal.mem_comap, this]
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff S1 Q _).2 ht
  have h𝔭c : 𝔭.primeCompl ≤ R'⁰ := fun m hm =>
    mem_nonZeroDivisors_of_ne_zero fun h0 => hm (h0 ▸ 𝔭.zero_mem)
  let S2 := Localization.subalgebra.ofField (FractionRing A) 𝔭.primeCompl h𝔭c
  have memS2 : ∀ z, z ∈ S2 ↔ ∃ (a s : R') (_ : s ∈ 𝔭.primeCompl),
      z = (a : FractionRing A) * (s : FractionRing A)⁻¹ := fun z => Iff.rfl
  have regS2 : IsRegularLocalRing S2 := by
    have := _root_.Desingularization.FunctorialResolution.SncCharts.ChartTransfer.isRegularLocalRing_of_isSimpleNormalCrossing (hsnc 𝔭 ht𝔭)
    exact IsRegularLocalRing.of_ringEquiv (IsLocalization.algEquiv 𝔭.primeCompl (Localization.AtPrime 𝔭) S2).toRingEquiv
  have : IsIntegrallyClosed S2 := _root_.Desingularization.SemistableReduction.SchemeModels.IntegrallyClosedOfRegular.isIntegrallyClosed_of_isRegularLocalRing S2
  have : IsFractionRing S2 (FractionRing A) := _root_.Desingularization.FunctorialResolution.AdicRegularityDescent.NormalizedBlowup.isFractionRing_subalgebra S2 fun a => S2.algebraMap_mem (algebraMap A R' a)
  have intS2' : ∀ z : FractionRing A, IsIntegral S2 z → z ∈ S2 := by
    intro z hz
    obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 hz
    rw [← hy]; exact y.2
  have intS2 : ∀ z : FractionRing A, IsIntegral R' z → z ∈ S2 := fun z hz =>
    intS2' z (_root_.Desingularization.FunctorialResolution.AdicRegularityDescent.NormalizedBlowup.isIntegral_of_algebraMap_comp ((R'.val : R' →+* FractionRing A).codRestrict S2 fun r => S2.algebraMap_mem r)
      (RingHom.ext fun _ => rfl) hz)
  have invR : ∀ m : R', m ∉ 𝔭 → (m : FractionRing A) ≠ 0 ∧ (m : FractionRing A)⁻¹ ∈ S1 := by
    intro m hm
    rw [mem𝔭, not_not] at hm
    exact (_root_.Desingularization.FunctorialResolution.AdicRegularityDescent.NormalizedBlowup.isUnit_subalgebra_iff S1 (incl m)).1 hm
  have S21 : ∀ z ∈ S2, z ∈ S1 := by
    intro z hz
    obtain ⟨a, s, hs, rfl⟩ := (memS2 z).1 hz
    exact mul_mem (R'S1 a a.2) (invR s (Ideal.mem_primeCompl_iff.1 hs)).2
  have unitS2 : ∀ z (hz : z ∈ S2), IsUnit (⟨z, S21 z hz⟩ : S1) → IsUnit (⟨z, hz⟩ : S2) := by
    intro z hz hu1
    by_contra hnu
    obtain ⟨a, s, hs, rfl⟩ := (memS2 _).1 hz
    have ha : a ∈ 𝔭 := by
      by_contra ha
      refine hnu ((_root_.Desingularization.FunctorialResolution.AdicRegularityDescent.NormalizedBlowup.isUnit_subalgebra_iff S2 _).2 ⟨?_, ?_⟩)
      · exact mul_ne_zero (invR a ha).1 (inv_ne_zero (invR s (Ideal.mem_primeCompl_iff.1 hs)).1)
      · rw [mul_inv, inv_inv, mul_comm]
        exact (memS2 _).2 ⟨s, a, Ideal.mem_primeCompl_iff.2 ha, rfl⟩
    rw [mem𝔭] at ha
    apply ha
    have hsu : IsUnit (incl s) := by
      have := Ideal.mem_primeCompl_iff.1 hs
      rwa [mem𝔭, not_not] at this
    convert hu1.mul hsu using 1
    apply Subtype.ext
    change (a : FractionRing A) = (a : FractionRing A) * (s : FractionRing A)⁻¹ * s
    rw [inv_mul_cancel_right₀ (invR s (Ideal.mem_primeCompl_iff.1 hs)).1]
  have hvS2 : v ∈ S2 := intS2 v hv
  have huS2 : u ∈ S2 := by
    have hv0 : v ≠ 0 := right_ne_zero_of_mul_eq_one huv
    have hvinv : v⁻¹ = u := by rw [inv_eq_of_mul_eq_one_left huv]
    have hu1 : IsUnit (⟨v, S21 v hvS2⟩ : S1) :=
      (_root_.Desingularization.FunctorialResolution.AdicRegularityDescent.NormalizedBlowup.isUnit_subalgebra_iff S1 _).2 ⟨hv0, by rw [hvinv]; exact N'S1 u hu⟩
    have := ((_root_.Desingularization.FunctorialResolution.AdicRegularityDescent.NormalizedBlowup.isUnit_subalgebra_iff S2 _).1 (unitS2 v hvS2 hu1)).2
    rwa [hvinv] at this
  have R₂S2 : ∀ y ∈ R₂, y ∈ S2 := by
    intro y hy
    have hle : Algebra.adjoin A (insert u {z | IsIntegral R' z}) ≤ S2.restrictScalars A := by
      rw [Algebra.adjoin_le_iff]
      rintro z (rfl | hz)
      · exact huS2
      · exact intS2 z hz
    exact hle (h2 hy)
  have N'S2 : ∀ n ∈ N', n ∈ S2 := by
    intro n hn
    obtain ⟨p, pm, pe⟩ := h3 n hn
    exact intS2' n (_root_.Desingularization.FunctorialResolution.AdicRegularityDescent.NormalizedBlowup.isIntegral_of_algebraMap_comp ((R₂.val : R₂ →+* FractionRing A).codRestrict S2 fun y => R₂S2 y y.2)
      (RingHom.ext fun _ => rfl) ⟨p, pm, pe⟩)
  have S12 : ∀ z ∈ S1, z ∈ S2 := by
    intro z hz
    obtain ⟨a, s, hs, rfl⟩ := (memS1 z).1 hz
    have hsQ : s ∉ Q := Ideal.mem_primeCompl_iff.1 hs
    have hsS2 := N'S2 s s.2
    have hs0 : (s : FractionRing A) ≠ 0 := fun h0 => hsQ (by
      have : s = 0 := Subtype.ext h0
      rw [this]; exact Q.zero_mem)
    have hsu : IsUnit (⟨(s : FractionRing A), S21 _ hsS2⟩ : S1) :=
      (_root_.Desingularization.FunctorialResolution.AdicRegularityDescent.NormalizedBlowup.isUnit_subalgebra_iff S1 _).2 ⟨hs0, invS1 s hsQ⟩
    exact mul_mem (N'S2 a a.2) ((_root_.Desingularization.FunctorialResolution.AdicRegularityDescent.NormalizedBlowup.isUnit_subalgebra_iff S2 _).1 (unitS2 _ hsS2 hsu)).2
  let e : Localization.AtPrime 𝔭 ≃+* Localization.AtPrime Q :=
    ((IsLocalization.algEquiv 𝔭.primeCompl (Localization.AtPrime 𝔭) S2).toRingEquiv.trans
      (_root_.Desingularization.FunctorialResolution.AdicRegularityDescent.NormalizedBlowup.subalgebraEquivOfMem S2 S1 fun z => ⟨S21 z, S12 z⟩)).trans
      (IsLocalization.algEquiv Q.primeCompl S1 (Localization.AtPrime Q)).toRingEquiv
  refine _root_.Desingularization.FunctorialResolution.SncCharts.ChartTransfer.isSimpleNormalCrossing_of_ringEquiv e _ _ ?_ (hsnc 𝔭 ht𝔭)
  have e1 : (IsLocalization.algEquiv 𝔭.primeCompl (Localization.AtPrime 𝔭) S2)
      (algebraMap R' (Localization.AtPrime 𝔭) (algebraMap A R' t)) = algebraMap R' S2 (algebraMap A R' t) :=
    AlgEquiv.commutes _ _
  have e2 : _root_.Desingularization.FunctorialResolution.AdicRegularityDescent.NormalizedBlowup.subalgebraEquivOfMem S2 S1 (fun z => ⟨S21 z, S12 z⟩) (algebraMap R' S2 (algebraMap A R' t)) =
      algebraMap N' S1 (algebraMap A N' t) := Subtype.ext rfl
  have e3 : (IsLocalization.algEquiv Q.primeCompl S1 (Localization.AtPrime Q)) (algebraMap N' S1 (algebraMap A N' t)) =
      algebraMap N' (Localization.AtPrime Q) (algebraMap A N' t) := AlgEquiv.commutes _ _
  show (IsLocalization.algEquiv Q.primeCompl S1 (Localization.AtPrime Q))
    (_root_.Desingularization.FunctorialResolution.AdicRegularityDescent.NormalizedBlowup.subalgebraEquivOfMem S2 S1 (fun z => ⟨S21 z, S12 z⟩) ((IsLocalization.algEquiv 𝔭.primeCompl (Localization.AtPrime 𝔭) S2)
      (algebraMap R' (Localization.AtPrime 𝔭) (algebraMap A R' t)))) = _
  rw [e1, e2, e3]

end

end Desingularization.FunctorialResolution.SncCharts.ChartTransfer.RingEquivalences
