import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.BaseRingProperties.CompletionRingHomUniqueness
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.CompletionFrobeniusPair
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.PBasisLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.PBasis
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChartCorrespondence.CompletionSeparability
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison IsLocalRing
universe u

def IsDerivationAlong {B T N : Type u} [CommRing B] [CommRing T] [AddCommGroup N] [Module T N] (g : B →+* T) (δ : B → N) : Prop :=
  (∀ x y, δ (x + y) = δ x + δ y) ∧ ∀ x y, δ (x * y) = g x • δ y + g y • δ x

def IsGradient (p : ℕ) {B : Type u} [CommRing B] {d : ℕ} (t : Fin d → B) (b : B) (c : Fin d → B) : Prop :=
  ∀ (T N : Type u) [CommRing T] [AddCommGroup N] [Module T N] (g : B →+* T) (δ : B → N), (p : T) = 0 → IsDerivationAlong g δ →
    δ b = ∑ k, g (c k) • δ (t k)

theorem IsDerivationAlong.map_pow_succ {B T N : Type u} [CommRing B] [CommRing T] [AddCommGroup N] [Module T N] {g : B →+* T} {δ : B → N}
    (h : IsDerivationAlong g δ) (x : B) (m : ℕ) : δ (x ^ (m + 1)) = ((m + 1 : ℕ) * g x ^ m : T) • δ x := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, h.2, ih, smul_smul, ← add_smul, map_pow]; congr 1; push_cast; ring

theorem exists_isGradient {p : ℕ} (hp : p.Prime) {B : Type u} [CommRing B] {d : ℕ} {t : Fin d → B} (ht : IsPBasisOfRing p t) (b : B) :
    ∃ c, IsGradient p t b c := by
  classical
  have hpow : ∀ x : B, IsGradient p t (x ^ p) 0 := fun x T N _ _ _ g δ h0 h => by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
    rw [h.map_pow_succ, h0]; simp
  let M : Subsemiring B :=
    { carrier := {b | ∃ c, IsGradient p t b c}
      zero_mem' := ⟨0, by simpa [hp.ne_zero] using hpow 0⟩
      one_mem' := ⟨0, by simpa using hpow 1⟩
      add_mem' := fun ⟨c, h⟩ ⟨c', h'⟩ => ⟨c + c', fun T N _ _ _ g δ h0 hd => by
        rw [hd.1, h T N g δ h0 hd, h' T N g δ h0 hd, ← Finset.sum_add_distrib]; simp [add_smul]⟩
      mul_mem' := fun {x y} ⟨c, h⟩ ⟨c', h'⟩ => ⟨fun k => x * c' k + y * c k, fun T N _ _ _ g δ h0 hd => by
        rw [hd.2, h T N g δ h0 hd, h' T N g δ h0 hd, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
        simp [add_smul, smul_smul]⟩ }
  have htM : ∀ i, t i ∈ M := fun i => ⟨Pi.single i 1, fun T N _ _ _ g δ _ _ => by
    rw [Finset.sum_eq_single i (fun k _ hk => by simp [Pi.single_eq_of_ne hk]) (by simp)]; simp⟩
  obtain ⟨c, hc, -⟩ := ht b
  have : b ∈ M := hc ▸ M.sum_mem fun α _ => M.mul_mem ⟨0, hpow _⟩ (M.prod_mem fun i _ => M.pow_mem (htM i) _)
  exact this

theorem hasNonzeroJacobianOverPBasis_of_perturbation {p : ℕ} (hp : p.Prime) {B K L : Type u} [CommRing B] [Field K] [Field L] [Algebra K L] (hL : (p : L) = 0)
    {d : ℕ} {t : Fin d → B} (g : B →+* L) (ht : IsPBasisOfRing p fun i => g (t i)) (φ : Fin d → B)
    (M : Matrix (Fin d) (Fin d) B) (hM : ∀ i, IsGradient p t (φ i) (M i)) (π : B) (m : ℕ) (r y : Fin d → B)
    (N : Matrix (Fin d) (Fin d) B) (hN : ∀ i, IsGradient p t (y i) (N i)) (h1 : ∀ i, φ i = r i + π ^ (p * m) * y i)
    (u : Fin d → K) (hu : ∀ i, algebraMap K L (u i) = g (r i)) (hdet : g (M - π ^ (p * m) • N).det ≠ 0) :
    HasNonzeroJacobianOverPBasis p K L := by
  have hD : IsDerivationAlong g fun b => KaehlerDifferential.D ℤ L (g b) :=
    ⟨fun x y => by simp only [map_add], fun x y => by simp only [map_mul]; exact (KaehlerDifferential.D ℤ L).leibniz _ _⟩
  refine ⟨d, _, u, g.mapMatrix (M - π ^ (p * m) • N), ht, by rwa [← RingHom.map_det], fun i => ?_⟩
  have e1 := hM i _ _ g _ hL hD
  have e2 := hN i _ _ g _ hL hD
  have e3 : KaehlerDifferential.D ℤ L (g (π ^ (p * m))) = 0 := by
    obtain ⟨l, hl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
    have h := hD.map_pow_succ (π ^ m) l
    rw [← Nat.succ_eq_add_one, ← hl, hL, zero_mul, zero_smul] at h
    rw [mul_comm, pow_mul]; exact h
  have e4 := hD.1 (r i) (π ^ (p * m) * y i)
  have e5 := hD.2 (π ^ (p * m)) (y i)
  beta_reduce at e1 e2 e4 e5
  rw [h1 i, e4, e5, e3, smul_zero, add_zero, e2] at e1
  rw [hu, eq_sub_of_add_eq e1, Finset.smul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, map_sub,
    map_mul, sub_smul, smul_smul]

theorem fractionFieldSeparableOfFinite_of_det_ne_zero (p : ℕ) [hp : Fact p.Prime] {B O' A₀ : Type u} [CommRing B] {d : ℕ} {t : Fin d → B} (ht : IsPBasisOfRing p t)
    (hB : (p : B) = 0) (z : Ideal B) [z.IsPrime] [CommRing O'] [IsLocalRing O'] [IsNoetherianRing O'] [Algebra B O']
    [IsLocalization.AtPrime O' z] [IsDomain (CohenStructureAndGRings.LocalCompletion O')] [CommRing A₀] [IsDomain A₀] [Algebra A₀ (CohenStructureAndGRings.LocalCompletion O')]
    (φ : Fin d → B) (M : Matrix (Fin d) (Fin d) B) (hM : ∀ i, IsGradient p t (φ i) (M i)) (hdet : algebraMap B O' M.det ≠ 0)
    (π : B) (hπ : π ∈ z) (happ : ∀ (m : ℕ) (i), ∃ r y a₀, φ i = r + π ^ m * y ∧
      algebraMap A₀ (CohenStructureAndGRings.LocalCompletion O') a₀ = algebraMap O' _ (algebraMap B O' r)) : FractionFieldSeparableOfFinite A₀ (CohenStructureAndGRings.LocalCompletion O') := by
  classical
  have c' := isCompletionOf_localCompletion O'
  have := c'.ff
  have hO : (p : O') = 0 := by rw [← map_natCast (algebraMap B O'), hB, map_zero]
  have hA : (p : CohenStructureAndGRings.LocalCompletion O') = 0 := by rw [← map_natCast (algebraMap O' (CohenStructureAndGRings.LocalCompletion O')), hO, map_zero]
  have : CharP O' p := (CharP.charP_iff_prime_eq_zero hp.out).2 hO
  have hL : (p : FractionRing (CohenStructureAndGRings.LocalCompletion O')) = 0 := by rw [← map_natCast (algebraMap (CohenStructureAndGRings.LocalCompletion O') _), hA, map_zero]
  have : CharP (FractionRing (CohenStructureAndGRings.LocalCompletion O')) p := (CharP.charP_iff_prime_eq_zero hp.out).2 hL
  have q : ∀ (T : Type u) [CommRing T], (p : T) = 0 → ∃ e : (T ⧸ Ideal.span {(p : T)}) ≃+* T, ∀ x, e (Ideal.Quotient.mk _ x) = x :=
    fun T _ h => ⟨(Ideal.quotEquivOfEq (Ideal.span_singleton_eq_bot.2 h)).trans (RingEquiv.quotientBot T), fun _ => rfl⟩
  have t1 := CompletedCoordinateChart.PBasisLocalization.isPBasisOfRing_localization p (S := O') z.primeCompl ht
  obtain ⟨e1, he1⟩ := q O' hO
  obtain ⟨e2, he2⟩ := q _ hA
  have t2 := PBasisPairQuotient.isPBasis_quotient_adicCompletion hp.out (t := fun i => algebraMap B O' (t i))
    ((isPBasisOfRing_map_ringEquiv_iff e1 _).1 (by simpa only [he1] using t1)) (maximalIdeal O') c'.noeth
  have t3 : IsPBasisOfRing p fun i => algebraMap O' (CohenStructureAndGRings.LocalCompletion O') (algebraMap B O' (t i)) := by
    simpa only [he2] using (isPBasisOfRing_map_ringEquiv_iff e2 _).2 t2
  have t4 := CompletedCoordinateChart.PBasisLocalization.isPBasisOfRing_localization p (S := FractionRing (CohenStructureAndGRings.LocalCompletion O')) (nonZeroDivisors _) t3
  let g : B →+* FractionRing (CohenStructureAndGRings.LocalCompletion O') := (algebraMap _ _).comp ((algebraMap O' (CohenStructureAndGRings.LocalCompletion O')).comp (algebraMap B O'))
  choose r y a₀ h1 h2 using happ
  choose N hN using fun m i => exists_isGradient hp.out ht (y m i)
  obtain ⟨m, hm⟩ : ∃ m, algebraMap B O' (M - π ^ (p * m) • Matrix.of (N (p * m))).det ≠ 0 := by
    by_contra hn
    push Not at hn
    apply hdet
    rw [← Ideal.mem_bot, ← Ideal.iInf_pow_eq_bot_of_isLocalRing (maximalIdeal O') (maximalIdeal.isMaximal _).ne_top,
      Ideal.mem_iInf]
    intro m
    let f := (Ideal.Quotient.mk (maximalIdeal O' ^ m)).comp (algebraMap B O')
    have hf : f (π ^ (p * m)) = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (by
      rw [map_pow]
      exact Ideal.pow_le_pow_right (Nat.le_mul_of_pos_left m hp.out.pos)
        (Ideal.pow_mem_pow ((IsLocalization.AtPrime.to_map_mem_maximal_iff O' z π).2 hπ) _))
    have e : f M.det = f (M - π ^ (p * m) • Matrix.of (N (p * m))).det := by
      rw [RingHom.map_det, RingHom.map_det]; congr 1; ext i k
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, map_sub,
        map_mul, hf, zero_mul, sub_zero]
    exact Ideal.Quotient.eq_zero_iff_mem.1 (e.trans (by rw [RingHom.comp_apply, hn m, map_zero]))
  refine @fractionFieldSeparableOfFinite_of_hasNonzeroJacobian p _ A₀ (CohenStructureAndGRings.LocalCompletion O') _ _ _ _ _ _ ?_
  intro _ _
  refine hasNonzeroJacobianOverPBasis_of_perturbation hp.out hL g t4 φ M hM π m _ _ (Matrix.of (N (p * m))) (hN _) (h1 (p * m))
    (fun i => algebraMap A₀ _ (a₀ (p * m) i)) (fun i => ?_) fun h => hm (FaithfulSMul.algebraMap_injective O' (CohenStructureAndGRings.LocalCompletion O')
      ((IsFractionRing.injective (CohenStructureAndGRings.LocalCompletion O') (FractionRing (CohenStructureAndGRings.LocalCompletion O')) (h.trans (map_zero _).symm)).trans
        (map_zero _).symm))
  rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply A₀ (CohenStructureAndGRings.LocalCompletion O'), h2]; rfl

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChartCorrespondence.CompletionSeparability
