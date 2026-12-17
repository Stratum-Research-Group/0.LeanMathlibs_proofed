import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CompleteLocalLogResolution.JacobianCriterion.JacobianCriterionSufficient
import Desingularization.LogResolution.JacobianAlgebraization.PBasisMvPowerSeries
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisTheorems
open IsLocalRing Module Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.RegularLocalRingCotangent Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness
universe u
namespace Desingularization.LogResolution.JacobianResolution.JacobianCriterion
variable {p : ℕ} [hp : Fact p.Prime]

theorem exists_dual_intDerivation_of_isPBasis {R : Type u} [CommRing R] [CharP R p] {ι : Type} [Fintype ι] [DecidableEq ι] {v : ι → R}
    (hv : IsPBasis p v) : ∃ d : ι → IntDerivation R, ∀ i j, (d j).1 (v i) = if i = j then 1 else 0 := by
  obtain ⟨b, hb⟩ := PBasisProperties.kaehlerBasisOfPBasis p R v hv
  refine ⟨fun j => ⟨(b.coord j).toAddMonoidHom.comp (KaehlerDifferential.D ℤ R).toLinearMap.toAddMonoidHom,
    fun x y => ?_⟩, fun i j => ?_⟩
  · change b.coord j (KaehlerDifferential.D ℤ R (x * y)) =
      x * b.coord j (KaehlerDifferential.D ℤ R y) + y * b.coord j (KaehlerDifferential.D ℤ R x)
    rw [Derivation.leibniz, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  · change b.coord j (KaehlerDifferential.D ℤ R (v i)) = _
    rw [← hb]; simp [Finsupp.single_apply]

theorem eq_zero_of_isPBasis_of_apply_eq_zero {R P : Type u} [CommRing R] [CommRing P] (hP : (p : P) = 0) (ψ : R →+* P) {ι : Type} [Fintype ι]
    [DecidableEq ι] {v : ι → R} (hv : IsPBasis p v) (δ : R →+ P) (hδ : ∀ a b, δ (a * b) = ψ a * δ b + ψ b * δ a)
    (h0 : ∀ i, δ (v i) = 0) (f : R) : δ f = 0 := by
  have h1 : δ 1 = 0 := by have := hδ 1 1; simpa using this
  have hpow : ∀ (a : R) (n : ℕ), δ (a ^ (n + 1)) = (n + 1 : ℕ) * ψ a ^ n * δ a := fun a n => by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, hδ, ih, map_pow]; push_cast; ring
  have hp' : ∀ a : R, δ (a ^ p) = 0 := fun a => by
    have := hpow a (p - 1)
    rwa [Nat.sub_add_cancel hp.out.one_le, hP, zero_mul, zero_mul] at this
  let S : Submonoid R := { carrier := {x | δ x = 0}, one_mem' := h1
                           mul_mem' := fun {a b} ha hb => by
                             change δ (a * b) = 0
                             rw [hδ, show δ a = 0 from ha, show δ b = 0 from hb]; simp }
  obtain ⟨a, ha, -⟩ := hv f
  rw [ha, map_sum]
  refine Finset.sum_eq_zero fun I _ => ?_
  exact (S.mul_mem (S.prod_mem fun i _ => S.pow_mem (h0 i) _) (hp' _) : pMonomial p v I * a I ^ p ∈ S)

theorem isFrobeniusFinite_of_forall_eq_sum_pMonomial {P : Type u} [CommRing P] [CharP P p] {ι : Type} [Fintype ι] [DecidableEq ι] (t : ι → P)
    (hs : ∀ f : P, ∃ a : (ι → Fin p) → P, f = ∑ I, pMonomial p t I * a I ^ p) : IsFrobeniusFinite p P := by
  classical
  letI alg : Algebra P P := (frobenius P p).toAlgebra
  change @Module.Finite P P _ _ alg.toModule
  refine (@Module.finite_def P P _ _ alg.toModule).2 ⟨Finset.univ.image (pMonomial p t), ?_⟩
  rw [eq_top_iff]
  rintro f -
  obtain ⟨a, rfl⟩ := hs f
  refine Submodule.sum_mem _ fun I _ => ?_
  have h := @Submodule.smul_mem P P _ _ alg.toModule (@Submodule.span P P _ _ alg.toModule
    ↑(Finset.univ.image (pMonomial p t))) _ (a I) (@Submodule.subset_span P P _ _ alg.toModule _ (pMonomial p t I) (by simp))
  convert h using 1
  change _ = frobenius P p (a I) * pMonomial p t I
  rw [frobenius_def, mul_comm]

theorem map_sum_pMonomial_mul_pow {R P : Type u} [CommRing R] [CommRing P] (ψ : R →+* P) {ι : Type} [Fintype ι] [DecidableEq ι]
    (t : ι → R) (a : (ι → Fin p) → R) :
    ψ (∑ I, pMonomial p t I * a I ^ p) = ∑ I, pMonomial p (ψ ∘ t) I * ψ (a I) ^ p := by
  simp [pMonomial, map_sum, map_prod]

theorem exists_eq_sum_pMonomial_localization_of_isPBasis {R : Type u} [CommRing R] (q : Ideal R) [q.IsPrime] {ι : Type} [Fintype ι] [DecidableEq ι]
    {v : ι → R} (hv : IsPBasis p v) (f : Localization.AtPrime q) :
    ∃ a : (ι → Fin p) → Localization.AtPrime q, f = ∑ I, pMonomial p (algebraMap R _ ∘ v) I * a I ^ p := by
  obtain ⟨⟨r, s⟩, rfl⟩ := IsLocalization.mk'_surjective q.primeCompl f
  obtain ⟨a, ha, -⟩ := hv (r * s ^ (p - 1))
  refine ⟨fun I => algebraMap R _ (a I) * IsLocalization.mk' _ 1 s, ?_⟩
  have h1 := map_sum_pMonomial_mul_pow (p := p) (algebraMap R (Localization.AtPrime q)) v a
  rw [← ha] at h1
  simp only [mul_pow, ← mul_assoc, ← Finset.sum_mul]
  rw [← h1, map_mul, map_pow, IsLocalization.mk'_eq_mul_mk'_one, mul_assoc]
  congr 1
  have h2 : algebraMap R (Localization.AtPrime q) s * IsLocalization.mk' _ 1 s = 1 := by
    rw [IsLocalization.mk'_spec']; simp
  obtain ⟨n, hn⟩ : ∃ n, p = n + 1 := ⟨p - 1, (Nat.sub_add_cancel hp.out.one_le).symm⟩
  rw [show p - 1 = n by omega]
  conv_rhs => rw [hn, pow_succ, ← mul_assoc, ← mul_pow, h2, one_pow, one_mul]

theorem exists_dual_intDerivation_of_linearIndependent {P : Type u} [CommRing P] [IsRegularLocalRing P] [CharP P p] {ι : Type} [Fintype ι]
    [DecidableEq ι] (t : ι → P) (hs : ∀ f : P, ∃ a : (ι → Fin p) → P, f = ∑ I, pMonomial p t I * a I ^ p) {n : ℕ}
    (f : Fin n → maximalIdeal P)
    (hl : LinearIndependent (ResidueField P) fun i => (maximalIdeal P).toCotangent (f i)) :
    ∃ d : Fin n → IntDerivation P, ∀ i j, (d j).1 (f i) = if i = j then 1 else 0 := by
  classical
  set J := Ideal.span (Set.range fun i => (f i : P)) with hJ
  obtain ⟨k, y, hk, hy⟩ := exists_lift_complement_cotangentImageOfIdeal J
  have h2 := le_finrank_cotangentImageOfIdeal_of_linearIndependent J f (fun i => Ideal.subset_span ⟨i, rfl⟩) hl
  let u : Fin (n + k) → P := Fin.append (fun i => (f i : P)) fun j => (y j : P)
  have hu : Ideal.span (Set.range u) = maximalIdeal P := by
    refine le_antisymm (Ideal.span_le.2 ?_) (hy.trans (sup_le (Ideal.span_mono ?_) (Ideal.span_mono ?_)))
    · rintro _ ⟨i, rfl⟩
      refine Fin.addCases (fun i => ?_) (fun j => ?_) i
      · simp only [u, Fin.append_left]; exact (f i).2
      · simp only [u, Fin.append_right]; exact (y j).2
    · rintro _ ⟨i, rfl⟩; exact ⟨Fin.castAdd k i, by simp [u]⟩
    · rintro _ ⟨i, rfl⟩; exact ⟨Fin.natAdd n i, by simp [u]⟩
  have h3 : (maximalIdeal P).spanFinrank ≤ n + k := hu ▸ spanFinrank_span_range_le u
  have h4 := spanFinrank_maximalIdeal_eq_finrank_cotangentSpace P
  have hdim : ringKrullDim P = (n + k : ℕ) := by
    rw [← IsRegularLocalRing.spanFinrank_maximalIdeal, show (maximalIdeal P).spanFinrank = n + k by omega]
  have : CharP (ResidueField P) p := (CharP.charP_iff_prime_eq_zero hp.out).2 (by
    rw [← map_natCast (residue P), CharP.cast_eq_zero, map_zero])
  have hF : IsFrobeniusFinite p (ResidueField P) := isFrobeniusFinite_of_forall_eq_sum_pMonomial (residue P ∘ t) fun x => by
    obtain ⟨x, rfl⟩ := residue_surjective x
    obtain ⟨a, rfl⟩ := hs x
    exact ⟨_, map_sum_pMonomial_mul_pow _ t a⟩
  obtain ⟨⟨e, w, hw⟩, -⟩ := PBasisProperties.hasUniquePDegreeOfFrobeniusFinite p _ hF
  choose W hW using fun i => residue_surjective (w i)
  have hb := PBasisProperties.isPBasisRegularParamsAppendResidueLift p P inferInstance (isFrobeniusFinite_of_forall_eq_sum_pMonomial t hs) (n + k) e u W hu hdim
    (by rwa [show residue P ∘ W = w from funext hW])
  obtain ⟨d, hd⟩ := exists_dual_intDerivation_of_isPBasis hb
  refine ⟨fun j => d (Fin.castAdd e (Fin.castAdd k j)), fun i j => ?_⟩
  have := hd (Fin.castAdd e (Fin.castAdd k i)) (Fin.castAdd e (Fin.castAdd k j))
  simpa [u, Fin.ext_iff] using this

end Desingularization.LogResolution.JacobianResolution.JacobianCriterion
