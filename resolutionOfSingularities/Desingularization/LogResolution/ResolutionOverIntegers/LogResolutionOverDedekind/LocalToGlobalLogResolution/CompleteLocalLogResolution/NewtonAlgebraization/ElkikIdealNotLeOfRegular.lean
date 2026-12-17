import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CompleteLocalLogResolution.SncIdealFamilyDefs
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CompleteLocalLogResolution.JacobianCriterion.JacobianCriterionNecessary
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionAtPrimes.StrictNormalCrossingsSpreading.StrictNormalCrossingsStalk
open IsLocalRing Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness Desingularization.LogResolution.JacobianResolution Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.OpennessOfStrictNormalCrossingsLocus Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.RegularLocalRingCotangent

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction

namespace AssociatedParameterSystems

theorem exists_isRegularParameterSystem_associated_of_isSnc {O : Type u} [CommRing O] [IsLocalRing O] {ι : Type} (y : ι → O) {m : ℕ} (σ : Fin m → ι)
    (hσ : Function.Injective σ) (hm : ∀ i, y (σ i) ∈ maximalIdeal O) (h : IsSncIdealFamily O ⊤ (fun j => Ideal.span {y j})) :
    IsRegularLocalRing O ∧ ∃ (n : ℕ) (z : Fin n → O) (k : Fin m → Fin n), Desingularization.LogResolution.CharZeroEmbeddedResolution.IsRegularParameterSystem O n z ∧
      Function.Injective k ∧ ∀ i, Associated (z (k i)) (y (σ i)) := by
  classical
  obtain ⟨hreg, n, z, b, a, hz, hP, hH, h1, h2, h3⟩ := h
  have hzm : ∀ k, z k ∈ maximalIdeal O := fun k => hz.1 ▸ Ideal.subset_span ⟨k, rfl⟩
  have hne : maximalIdeal O ≠ ⊤ := (maximalIdeal.isMaximal O).ne_top
  have hb : ∀ k, b k = 0 := by
    intro k
    by_contra hk
    have hmem : ∏ k', z k' ^ b k' ∈ maximalIdeal O := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
      exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ (hzm k) _ (Nat.pos_of_ne_zero hk))
    have htop : (⊤ : Ideal O) ≤ maximalIdeal O := by
      rw [hP, Ideal.span_singleton_le_iff_mem]; exact hmem
    exact hne (top_le_iff.1 htop)
  have hex : ∀ i, ∃ k, a (σ i) k ≠ 0 := by
    intro i
    by_contra hk
    push_neg at hk
    have h0 : Ideal.span {y (σ i)} = ⊤ := by
      have h5 := hH (σ i)
      dsimp only at h5
      rw [h5]; simp [hk]
    exact ((mem_maximalIdeal _).1 (hm i)) (Ideal.span_singleton_eq_top.1 h0)
  choose k hk using hex
  have ha1 : ∀ i k', a (σ i) k' = if k' = k i then 1 else 0 := by
    intro i k'
    split_ifs with h'
    · subst h'
      have := h1 (σ i) (k i) (hb _)
      have := hk i
      omega
    · by_contra hne'
      exact h' (h2 (σ i) k' (k i) (hb _) (hb _) hne' (hk i))
  have hprod : ∀ i, ∏ k', z k' ^ a (σ i) k' = z (k i) := by
    intro i
    simp only [ha1]
    rw [Finset.prod_eq_single (k i) (fun k' _ hk' => by simp [hk']) (by simp)]
    simp
  have := hreg
  refine ⟨hreg, n, z, k, hz, fun i i' he => hσ (h3 (σ i) (σ i') (k i) (hb _) (hk i) (by rw [he]; exact hk i')),
    fun i => ?_⟩
  have := hH (σ i)
  dsimp only at this
  rw [hprod] at this
  exact (Ideal.span_singleton_eq_span_singleton.1 this).symm

theorem isCotangentLinearIndependent_of_associated {O : Type u} [CommRing O] [IsRegularLocalRing O] {n m : ℕ} (z : Fin n → O)
    (hz : Desingularization.LogResolution.CharZeroEmbeddedResolution.IsRegularParameterSystem O n z) (k : Fin m → Fin n) (hk : Function.Injective k)
    (w : Fin m → O) (hw : ∀ i, Associated (z (k i)) (w i)) : LinearIndependentCotangent w := by
  classical
  have hz' := linearIndependentCotangent_of_isRegularParameterSystem z hz
  choose u hu using hw
  refine ⟨fun i => by rw [← hu i]; exact Ideal.mul_mem_right _ _ (hz'.1 (k i)), fun r hr i => ?_⟩
  set R : Fin n → O := fun k' => ∑ i', if k i' = k' then r i' * u i' else 0 with hR
  have hsum : ∑ k', R k' * z k' = ∑ i', r i' * w i' := by
    simp only [hR, Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i' _ => ?_
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _), ← hu i']
    ring
  have hRi := hz'.2 R (by rw [hsum]; exact hr) (k i)
  have hRk : R (k i) = r i * u i := by
    simp only [hR]
    rw [Finset.sum_eq_single i (fun i' _ hi' => by rw [if_neg (fun h => hi' (hk h))]) (by simp)]
    simp
  rw [hRk] at hRi
  exact (Ideal.mul_unit_mem_iff_mem _ (u i).isUnit).1 hRi

theorem isCotangentLinearIndependent_append_of_map_eq_zero {P O : Type u} [CommRing P] [IsLocalRing P] [CommRing O] [IsLocalRing O] (ψ : P →+* O)
    [IsLocalHom ψ] {n m : ℕ} (f : Fin n → P) (w : Fin m → P) (hf : LinearIndependentCotangent f) (hf0 : ∀ i, ψ (f i) = 0)
    (hw : ∀ i, w i ∈ maximalIdeal P) (hy : LinearIndependentCotangent (fun i => ψ (w i))) : LinearIndependentCotangent (Fin.append f w) := by
  have hm : ∀ x ∈ maximalIdeal P, ψ x ∈ maximalIdeal O := fun x hx => by
    rw [mem_maximalIdeal, mem_nonunits_iff] at hx ⊢
    exact fun h => hx (isUnit_of_map_unit ψ x h)
  have hm' : ∀ x, ψ x ∈ maximalIdeal O → x ∈ maximalIdeal P := fun x hx => by
    rw [mem_maximalIdeal, mem_nonunits_iff] at hx ⊢
    exact fun h => hx (h.map ψ)
  have hsq : ∀ x ∈ maximalIdeal P ^ 2, ψ x ∈ maximalIdeal O ^ 2 := fun x hx => by
    have h1 : (maximalIdeal P).map ψ ≤ maximalIdeal O := Ideal.map_le_iff_le_comap.2 hm
    have := Ideal.mem_map_of_mem ψ hx
    rw [Ideal.map_pow] at this
    exact Ideal.pow_right_mono h1 2 this
  refine ⟨fun i => ?_, fun r hr => ?_⟩
  · induction i using Fin.addCases with
    | left i => simpa using hf.1 i
    | right i => simpa using hw i
  rw [Fin.sum_univ_add] at hr
  simp only [Fin.append_left, Fin.append_right] at hr
  have h2 : ∀ i, r (Fin.natAdd n i) ∈ maximalIdeal P := by
    intro i
    refine hm' _ (hy.2 (fun i => ψ (r (Fin.natAdd n i))) ?_ i)
    have := hsq _ hr
    simpa [map_add, map_sum, map_mul, hf0] using this
  have h3 : ∑ i, r (Fin.natAdd n i) * w i ∈ maximalIdeal P ^ 2 :=
    Ideal.sum_mem _ fun i _ => by rw [pow_two]; exact Ideal.mul_mem_mul (h2 i) (hw i)
  have h4 := hf.2 (fun i => r (Fin.castAdd m i)) ((Ideal.add_mem_iff_left _ h3).1 hr)
  intro i
  induction i using Fin.addCases with
  | left i => exact h4 i
  | right i => exact h2 i

end AssociatedParameterSystems

open Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction.AssociatedParameterSystems in
theorem elkikIdealWithVarsNotLeOfRegular (p : ℕ) [Fact p.Prime] : ElkikIdealWithVarsNotLeOfRegular.{u} p := by
  classical
  intro R B _ _ _ _ D v hv φ hφ c x Q _ hreg hsnc I hle
  have hxQ : ∀ i ∈ I, φ (x i) ∈ Q := fun i hi =>
    hle (Ideal.mem_sup_right (Ideal.subset_span ⟨i, Finset.mem_coe.2 hi, rfl⟩))
  set q := Q.comap φ
  let P := Localization.AtPrime q
  let BQ := Localization.AtPrime Q
  let ψ : P →+* BQ := Localization.localRingHom q Q φ rfl
  have hψ : ∀ r, ψ (algebraMap R P r) = algebraMap B BQ (φ r) := fun r => Localization.localRingHom_to_map _ _ _ _ r
  let Ik : Ideal P := (RingHom.ker φ).map (algebraMap R P)
  have hkq : RingHom.ker φ ≤ q := fun r hr => by
    change φ r ∈ Q; rw [(RingHom.mem_ker).1 hr]; exact Q.zero_mem
  have hI : Ik ≤ maximalIdeal P := by rw [← Localization.AtPrime.map_eq_maximalIdeal]; exact Ideal.map_mono hkq
  have hregB0 : IsRegularLocalRing BQ := hsnc.1
  have : IsRegularLocalRing (P ⧸ Ik) := IsRegularLocalRing.of_ringEquiv (JacobianCriterion.localizationAtPrimeQuotientKerEquiv φ hφ Q).symm
  obtain ⟨n, f, hf, hl⟩ := exists_span_eq_linearIndependent_toCotangent Ik hI
  have hf0 : ∀ i, ψ (f i) = 0 := fun i => by
    have h0 : (f i : P) ∈ Ik := hf ▸ Ideal.subset_span ⟨i, rfl⟩
    have h1 : (f i : P) ∈ (RingHom.ker φ).map (algebraMap R P) := h0
    rw [← JacobianCriterion.ker_localRingHom_eq_map_ker φ hφ Q] at h1
    exact (RingHom.mem_ker).1 h1
  have hP0 : (p : P) = 0 := by rw [← map_natCast (algebraMap R P), CharP.cast_eq_zero, map_zero]
  have : CharP P p := (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).2 hP0
  let m := I.card
  let σ : Fin m → Fin c := fun i => (I.equivFin.symm i).1
  have hσ : Function.Injective σ := fun i i' h => I.equivFin.symm.injective (Subtype.ext h)
  have hσI : ∀ i, σ i ∈ I := fun i => (I.equivFin.symm i).2
  have hym : ∀ i, algebraMap B BQ (φ (x (σ i))) ∈ maximalIdeal BQ := fun i =>
    (IsLocalization.AtPrime.to_map_mem_maximal_iff BQ Q _).2 (hxQ _ (hσI i))
  obtain ⟨hregB, nz, z, k, hz, hk, hassoc⟩ := exists_isRegularParameterSystem_associated_of_isSnc (fun j => algebraMap B BQ (φ (x j))) σ hσ hym hsnc
  let w : Fin m → P := fun i => algebraMap R P (x (σ i))
  have hw : ∀ i, w i ∈ maximalIdeal P := fun i =>
    (IsLocalization.AtPrime.to_map_mem_maximal_iff P q _).2 (show φ (x (σ i)) ∈ Q from hxQ _ (hσI i))
  have hy : LinearIndependentCotangent (fun i => ψ (w i)) := isCotangentLinearIndependent_of_associated z hz k hk _ fun i => by
    show Associated _ (ψ (algebraMap R P (x (σ i)))); rw [hψ]; exact hassoc i
  have hind := isCotangentLinearIndependent_append_of_map_eq_zero ψ (fun i => (f i : P)) w ((linearIndependent_toCotangent_iff _ (fun i => (f i).2)).1 hl) hf0 hw hy
  let g : Fin (n + m) → maximalIdeal P := fun i => ⟨Fin.append (fun i => (f i : P)) w i, hind.1 i⟩
  obtain ⟨δ, hδ⟩ := JacobianCriterion.exists_dual_intDerivation_of_linearIndependent (p := p) _ (JacobianCriterion.exists_eq_sum_pMonomial_localization_of_isPBasis q hv) g ((linearIndependent_toCotangent_iff _ hind.1).2 hind)
  have hδf : ∀ i j, (δ (Fin.castAdd m j)).1 (f i) = if i = j then 1 else 0 := fun i j => by
    have h1 := hδ (Fin.castAdd m i) (Fin.castAdd m j)
    simpa [g, Fin.ext_iff] using h1
  have hδw : ∀ i j, (δ (Fin.castAdd m j)).1 (w i) = 0 := fun i j => by
    have h1 := hδ (Fin.natAdd n i) (Fin.castAdd m j)
    have h2 : Fin.natAdd n i ≠ Fin.castAdd m j := fun h => by
      have h3 := congrArg Fin.val h
      simp at h3
      have := j.2
      omega
    rw [if_neg h2] at h1
    simpa [g] using h1
  have hfI : ∀ i, ∃ xx : RingHom.ker φ × q.primeCompl, (f i : P) * algebraMap R P xx.2 = algebraMap R P xx.1 := fun i =>
    (IsLocalization.mem_map_algebraMap_iff q.primeCompl P).1 (show (f i : P) ∈ Ik from hf ▸ Ideal.subset_span ⟨i, rfl⟩)
  choose xx hxx using hfI
  let F : Fin n → R := fun i => (xx i).1
  obtain ⟨G, hG⟩ := (IsNoetherian.noetherian (RingHom.ker φ) : (RingHom.ker φ).FG)
  have hsp : Ik = (Ideal.span (Set.range F)).map (algebraMap R P) := by
    refine le_antisymm (hf.symm.le.trans (Ideal.span_le.2 ?_)) (Ideal.map_mono (Ideal.span_le.2 ?_))
    · rintro _ ⟨i, rfl⟩
      have := Ideal.mem_map_of_mem (algebraMap R P) (Ideal.subset_span ⟨i, rfl⟩ : F i ∈ Ideal.span (Set.range F))
      rw [← hxx i, Ideal.mul_unit_mem_iff_mem _ (IsLocalization.map_units P (xx i).2)] at this
      exact this
    · rintro _ ⟨i, rfl⟩; exact (xx i).1.2
  have hg : ∀ gg : G, ∃ mm ∈ q.primeCompl, mm * (gg : R) ∈ Ideal.span (Set.range F) := fun gg =>
    (IsLocalization.algebraMap_mem_map_algebraMap_iff q.primeCompl P _ _).1
      (hsp ▸ Ideal.mem_map_of_mem _ (hG ▸ Ideal.subset_span gg.2))
  choose mm hmm hmm' using hg
  have hh : ∀ gg ∈ RingHom.ker φ, (∏ gg, mm gg) * gg ∈ Ideal.span (Set.range F) := fun gg hgg => by
    rw [← hG] at hgg
    refine Submodule.span_induction (fun gg hgg => ?_) (by simp) (fun a b _ _ ha hb => ?_) (fun c a _ ha => ?_) hgg
    · rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (⟨gg, hgg⟩ : G)), mul_comm (mm _), mul_assoc]
      exact Ideal.mul_mem_left _ _ (hmm' ⟨gg, hgg⟩)
    · rw [mul_add]; exact Ideal.add_mem _ ha hb
    · rw [smul_eq_mul, mul_left_comm]; exact Ideal.mul_mem_left _ _ ha
  obtain ⟨d, hd⟩ := JacobianCriterion.exists_dual_intDerivation_of_isPBasis hv
  obtain ⟨s, hs⟩ := IsLocalization.exist_integer_multiples_of_finite q.primeCompl
    (fun jk : Fin n × Fin D => (δ (Fin.castAdd m jk.1)).1 (algebraMap R P (v jk.2)))
  choose a ha using hs
  let Dr : Fin n → IntDerivation R := fun j => ⟨∑ k, (AddMonoidHom.mulLeft (a (j, k))).comp (d k).1, fun y z => by
    simp only [AddMonoidHom.finsetSum_apply, AddMonoidHom.comp_apply, AddMonoidHom.coe_mulLeft, (d _).2,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring⟩
  have hDr : ∀ j r, algebraMap R P ((Dr j).1 r) = algebraMap R P s * (δ (Fin.castAdd m j)).1 (algebraMap R P r) :=
    fun j r => by
    have := JacobianCriterion.eq_zero_of_isPBasis_of_apply_eq_zero hP0 (algebraMap R P) hv
      ((algebraMap R P).toAddMonoidHom.comp (Dr j).1 -
        (AddMonoidHom.mulLeft (algebraMap R P s)).comp ((δ (Fin.castAdd m j)).1.comp (algebraMap R P).toAddMonoidHom))
      (fun y z => ?_) (fun i => ?_) r
    · exact sub_eq_zero.1 this
    · change algebraMap R P ((Dr j).1 (y * z)) - algebraMap R P s * (δ (Fin.castAdd m j)).1 (algebraMap R P (y * z)) =
        algebraMap R P y * (algebraMap R P ((Dr j).1 z) - algebraMap R P s * (δ (Fin.castAdd m j)).1 (algebraMap R P z)) +
        algebraMap R P z * (algebraMap R P ((Dr j).1 y) - algebraMap R P s * (δ (Fin.castAdd m j)).1 (algebraMap R P y))
      rw [(Dr j).2, map_mul (algebraMap R P) y z, (δ _).2, map_add, map_mul, map_mul]; ring
    · change algebraMap R P ((Dr j).1 (v i)) - algebraMap R P s * (δ (Fin.castAdd m j)).1 (algebraMap R P (v i)) = 0
      have h1 : (Dr j).1 (v i) = a (j, i) := by
        simp [Dr, hd]
      rw [h1, ha, Algebra.smul_def, sub_self]
  have hkill : ∀ j i, ∃ t : q.primeCompl, (t : R) * (Dr j).1 (x (σ i)) = 0 := fun j i => by
    have h1 : algebraMap R P ((Dr j).1 (x (σ i))) = 0 := by
      rw [hDr]; have := hδw i j; simp only [w] at this; rw [this, mul_zero]
    exact (IsLocalization.map_eq_zero_iff q.primeCompl P _).1 h1
  choose tt htt using hkill
  let t : R := ∏ j, ∏ i, (tt j i : R)
  have ht : t ∈ q.primeCompl := q.primeCompl.prod_mem fun j _ => q.primeCompl.prod_mem fun i _ => (tt j i).2
  have htk : ∀ j i, t * (Dr j).1 (x (σ i)) = 0 := fun j i => by
    obtain ⟨e, he⟩ : (tt j i : R) ∣ t := dvd_trans (Finset.dvd_prod_of_mem (fun i => (tt j i : R)) (Finset.mem_univ i))
      (Finset.dvd_prod_of_mem (fun j => ∏ i, (tt j i : R)) (Finset.mem_univ j))
    rw [he, mul_comm (tt j i : R) e, mul_assoc, htt, mul_zero]
  let Dr' : Fin n → IntDerivation R := fun j => ⟨(AddMonoidHom.mulLeft t).comp (Dr j).1, fun y z => by
    show t * (Dr j).1 (y * z) = y * (t * (Dr j).1 z) + z * (t * (Dr j).1 y)
    rw [(Dr j).2]; ring⟩
  have hDr' : ∀ j r, algebraMap R P ((Dr' j).1 r) =
      algebraMap R P (t * s) * (δ (Fin.castAdd m j)).1 (algebraMap R P r) := fun j r => by
    show algebraMap R P (t * (Dr j).1 r) = _
    rw [map_mul, hDr, map_mul, mul_assoc]
  have hD'x : ∀ j, ∀ cc ∈ x '' (I : Set (Fin c)), (Dr' j).1 cc = 0 := by
    rintro j _ ⟨i, hi, rfl⟩
    have h := htk j (I.equivFin ⟨i, hi⟩)
    simp only [σ, Equiv.symm_apply_apply] at h
    exact h
  have hmemE : (∏ gg, mm gg) * jacobianDet Dr' F ∈ elkikIdeal (RingHom.ker φ) (x '' (I : Set (Fin c))) :=
    Ideal.subset_span ⟨n, F, Dr', _, fun i => (xx i).1.2, hh, hD'x, rfl⟩
  have hmem : (∏ gg, mm gg) * jacobianDet Dr' F ∈ q := hle (Ideal.mem_sup_left (Ideal.mem_map_of_mem φ hmemE))
  have hj := ((inferInstance : q.IsPrime).mem_or_mem hmem).resolve_left (q.primeCompl.prod_mem fun gg _ => hmm gg)
  have h0 : residue P (algebraMap R P (jacobianDet Dr' F)) = 0 :=
    (residue_eq_zero_iff _).2 ((IsLocalization.AtPrime.to_map_mem_maximal_iff P q _).2 hj)
  have h1 : ((residue P).comp (algebraMap R P)).mapMatrix (Matrix.of fun i j => (Dr' j).1 (F i)) =
      Matrix.diagonal fun i => residue P (algebraMap R P (t * s) * algebraMap R P (xx i).2) := by
    ext i j
    change residue P (algebraMap R P ((Dr' j).1 (F i))) = _
    rw [hDr', show algebraMap R P (F i) = _ from (hxx i).symm, (δ _).2, hδf, Matrix.diagonal_apply]
    have hf0' : residue P (f i : P) = 0 := (residue_eq_zero_iff (f i : P)).2 (f i).2
    split_ifs <;> simp [hf0']
  have h2 := ((residue P).comp (algebraMap R P)).map_det (Matrix.of fun i j => (Dr' j).1 (F i))
  rw [h1, Matrix.det_diagonal] at h2
  refine (Finset.prod_ne_zero_iff.2 fun i _ => ?_) (h2.symm.trans h0)
  exact (((IsLocalization.map_units P (⟨t * s, q.primeCompl.mul_mem ht s.2⟩ : q.primeCompl)).mul
    (IsLocalization.map_units P (xx i).2)).map (residue P)).ne_zero

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction
