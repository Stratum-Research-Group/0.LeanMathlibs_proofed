import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupModels.SncOfProductGenerator
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupModels.GenericPointOfStrictTransform
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.VanishingIdealSnc
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.StalkGeneralizations.GeneralizationPoint
open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ModelSchemeProperties

namespace SncAlongStrictTransform

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.StalkGeneralization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.AffineCharts Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SncBoundaryTransfer

theorem finset_prod_dvd_of_prime_of_not_dvd {R ι : Type*} [CommRing R] (t : ι → R) (ht : ∀ i, Prime (t i)) (hd : ∀ i j, i ≠ j → ¬ t i ∣ t j)
    (a : R) (ha : ∀ i, t i ∣ a) (s : Finset ι) : ∏ i ∈ s, t i ∣ a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    obtain ⟨c, rfl⟩ := ih
    rw [Finset.prod_insert hj, mul_comm]
    rcases (ht j).dvd_or_dvd (ha j) with h | h
    · obtain ⟨i, hi, hji⟩ := (ht j).exists_mem_finset_dvd h
      exact absurd hji (hd j i (by rintro rfl; exact hj hi))
    · exact mul_dvd_mul_left _ h

theorem prime_and_not_dvd_of_isRegularParameterSystem {R : Type u} [CommRing R] [IsRegularLocalRing R] {n : ℕ} {r : Fin n → R}
    (h : Desingularization.LogResolution.CharZeroEmbeddedResolution.IsRegularParameterSystem R n r) : (∀ l, Prime (r l)) ∧ ∀ i j, i ≠ j → ¬ r i ∣ r j :=
  Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncPrincipalIffRegularMonomial.prime_and_not_dvd_of_isPartOfRegularSystemOfParameters r (isPartOfRegularSystemOfParameters_of_span_eq r h.1 h.2.symm)

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] {S W : Scheme.{u}} [IsIntegral S] [IsIntegral W]

theorem stalkIdeal_comap_le_and_generalizationPrime_eq_span (hK : StalkGeneralizationCorrespondence.{u}) (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.SpecAxioms k) (M : FunctionFieldModel S k K) (M' : FunctionFieldModel W k K) (ν : W ⟶ S)
    (P : S.IdealSheafData) (hdom : ∀ w, Dominates (M'.point w) (M.point (ν.base w)))
    (hoff : ∀ w, (1 : K) ∈ pullback M.pointSpace (M.idealOfSheaf P) (M'.point w) → M'.point w ∈ M.pointSpace) {N : ℕ} (x : Fin N → S)
    (hxP : ∀ j, x j ∉ P.support) (w : W) {q : ℕ} (V : Fin q → Closeds W)
    (hsupp : ∀ y : W, y ∈ (P.comap ν).support ↔ ∃ i, y ∈ V i) (L : Fin (q + N) → Closeds W)
    (hLl : ∀ i, L (Fin.castAdd N i) = V i)
    (hLr : ∀ j, L (Fin.natAdd q j) = strictTransform ν (P.support : Set S) (closureOfPoint M (M.point (x j)) : Set S))
    {n : ℕ} (r : Fin n → W.presheaf.stalk w) (emb : {i : Fin (q + N) // w ∈ L i} ↪ Fin n) (hp : ∀ l, Prime (r l))
    (hI : ∀ i : {i : Fin (q + N) // w ∈ L i},
      stalkIdeal (Scheme.IdealSheafData.vanishingIdeal (L i.1)) w = Ideal.span {r (emb i)}) :
    (∀ (i : Fin q) (hi : w ∈ L (Fin.castAdd N i)), stalkIdeal (P.comap ν) w ≤ Ideal.span {r (emb ⟨_, hi⟩)}) ∧
    ∀ (j : Fin N) (hj : w ∈ L (Fin.natAdd q j)), ∃ (η : W) (h : η ⤳ w), M'.point η = M.point (x j) ∧
      generalizationPrime h = Ideal.span {r (emb ⟨_, hj⟩)} := by
  constructor
  · intro i hi
    have hIi : stalkIdeal (Scheme.IdealSheafData.vanishingIdeal (L (Fin.castAdd N i))) w = Ideal.span {r (emb ⟨_, hi⟩)} :=
      hI ⟨_, hi⟩
    obtain ⟨y, h, e1⟩ := hK.2.2.2.1 W w _ ((Ideal.span_singleton_prime (hp (emb ⟨_, hi⟩)).ne_zero).2 (hp _))
    have hy : y ∈ L (Fin.castAdd N i) := (hK.1 W _ w y h).2 (by rw [e1]; exact hIi.le)
    rw [← e1, ← mem_support_iff_stalkIdeal_le_generalizationPrime hK, hsupp]
    exact ⟨i, hLl i ▸ hy⟩
  · intro j hj
    have hIj : stalkIdeal (Scheme.IdealSheafData.vanishingIdeal (L (Fin.natAdd q j))) w = Ideal.span {r (emb ⟨_, hj⟩)} :=
      hI ⟨_, hj⟩
    obtain ⟨η, h, e1, hg⟩ := exists_isGenericPoint_strictTransform_closureOfPoint hK hB M M' ν P hdom hoff (x j) (hxP j) w (hLr j ▸ hj)
    refine ⟨η, h, e1, ?_⟩
    rw [← hIj, hLr j]
    exact (hK.2.1 W _ η w hg h).symm

theorem isSncAt_boundaryIdealWithDivisors_pullback [IsNoetherianRing k] (hK : StalkGeneralizationCorrespondence.{u}) (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.SpecAxioms k) (M : FunctionFieldModel S k K) (M' : FunctionFieldModel W k K) (ν : W ⟶ S)
    (P : S.IdealSheafData) (hC : IsFunctionFieldCompatible M M' ν) (hdom : ∀ w, Dominates (M'.point w) (M.point (ν.base w)))
    (hoff : ∀ w, (1 : K) ∈ pullback M.pointSpace (M.idealOfSheaf P) (M'.point w) → M'.point w ∈ M.pointSpace) {N : ℕ} (x : Fin N → S)
    (hxP : ∀ j, x j ∉ P.support) {m : ℕ} (D : Fin m → Set (Subalgebra k K))
    (hD : (⋃ i, D i) = Set.range fun j => M.point (x j)) (w : W) {q : ℕ} (V : Fin q → Closeds W)
    (hV : (⋃ j, (V j : Set W)) = ν.base ⁻¹' (P.support : Set S)) (L : Fin (q + N) → Closeds W)
    (hLl : ∀ i, L (Fin.castAdd N i) = V i)
    (hLr : ∀ j, L (Fin.natAdd q j) = strictTransform ν (P.support : Set S) (closureOfPoint M (M.point (x j)) : Set S))
    (hL : IsStrictNormalCrossingsFamilyAt W L w) (h2 : ∀ j, M'.point w ≤ M.point (x j) → w ∈ L (Fin.natAdd q j)) :
    IsSncAt (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback M.pointSpace (M.idealOfSheaf P)) D) (M'.point w) := by
  classical
  obtain ⟨hreg, n, r, emb, hr, hI⟩ := hL
  obtain ⟨hp, hnd⟩ := prime_and_not_dvd_of_isRegularParameterSystem hr
  have hsupp : ∀ y : W, y ∈ (P.comap ν).support ↔ ∃ i, y ∈ V i := by
    intro y
    rw [Scheme.IdealSheafData.support_comap]
    have h1 : y ∈ ν.base ⁻¹' (P.support : Set S) ↔ ∃ i, y ∈ V i := by rw [← hV]; simp
    exact h1
  obtain ⟨hVmem, hDmem⟩ := stalkIdeal_comap_le_and_generalizationPrime_eq_span hK hB M M' ν P hdom hoff x hxP w V hsupp L hLl hLr r emb hp hI
  have hpull : pullback M.pointSpace (M.idealOfSheaf P) (M'.point w) = stalkToField M' w '' (stalkIdeal (P.comap ν) w : Set (W.presheaf.stalk w)) := by
    rw [← idealOfSheafComapEqPullback_of_specAxioms k hB K S W M M' ν P hC hdom w, FunctionFieldModels.PullbackIdeal.idealOfSheaf_point]
  set R := M'.point w with hR
  set se := stalkEquivPoint M' w
  have : IsRegularLocalRing R := IsRegularLocalRing.of_ringEquiv se
  let z : Fin n → R := fun i => se (r i)
  have hzspan : Ideal.span (Set.range z) = maximalIdeal R := by
    have h1 : Ideal.map (se : W.presheaf.stalk w →+* R) (Ideal.span (Set.range r)) = Ideal.span (Set.range z) := by
      rw [Ideal.map_span, ← Set.range_comp]; rfl
    rw [← h1, hr.1]
    ext a
    rw [Ideal.map_comap_of_equiv, Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, IsLocalRing.mem_maximalIdeal,
      mem_nonunits_iff, mem_nonunits_iff]
    exact not_congr (isUnit_map_iff (se.symm : R →+* W.presheaf.stalk w) a)
  have hzdim : ringKrullDim R = n := by rw [← ringKrullDim_eq_of_ringEquiv se, ← hr.2]
  have hz : Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsPartOfRegularSystemOfParameters z := isPartOfRegularSystemOfParameters_of_span_eq z hzspan hzdim
  let qe := Fintype.equivFin {i : Fin (q + N) // w ∈ L i}
  let jj : Fin (Fintype.card {i : Fin (q + N) // w ∈ L i}) → Fin n := fun l => emb (qe.symm l)
  have hj : Function.Injective jj := emb.injective.comp qe.symm.injective
  refine isSncAt_of_radicalIn_eq_radicalIn_prod hB _ R _ (fun l => z (jj l)) (isPartOfRegularSystemOfParameters_comp_injective z hz jj hj) ?_
  have hprod : ((∏ l, z (jj l) : R) : K) = stalkToField M' w (∏ l, r (jj l)) := by
    rw [map_prod, SubmonoidClass.coe_finsetProd]
    rfl
  rw [hprod]
  set t := ∏ l, r (jj l) with ht
  have hdvd : ∀ i : {i : Fin (q + N) // w ∈ L i}, r (emb i) ∣ t := fun i => by
    have h1 := Finset.dvd_prod_of_mem (fun l => r (jj l)) (Finset.mem_univ (qe i))
    simpa [jj] using h1
  have hQ : ∀ i : {i : Fin (q + N) // w ∈ L i}, (Ideal.span {r (emb i)}).IsPrime := fun i =>
    (Ideal.span_singleton_prime (hp _).ne_zero).2 (hp _)
  have hin : ∀ i : {i : Fin (q + N) // w ∈ L i},
      {f | ∃ a ∈ pullback M.pointSpace (M.idealOfSheaf P) R, ∃ b ∈ Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.allDivisorsIdeal D R, f = a * b} ⊆
        stalkToField M' w '' (Ideal.span {r (emb i)} : Set (W.presheaf.stalk w)) := by
    rintro ⟨i, hi⟩ _ ⟨a, ha, b, hb, rfl⟩
    rw [hpull] at ha
    obtain ⟨a', ha', rfl⟩ := ha
    obtain ⟨b', rfl⟩ := (FunctionFieldModels.PullbackIdeal.mem_point_iff M').1 hb.1
    refine ⟨a' * b', ?_, map_mul _ _ _⟩
    induction i using Fin.addCases with
    | left i => exact Ideal.mul_mem_right _ _ (hVmem i hi ha')
    | right j =>
      obtain ⟨η, h, e1, e2⟩ := hDmem j hi
      refine Ideal.mul_mem_left _ _ ?_
      show b' ∈ Ideal.span {r (emb ⟨_, hi⟩)}
      rw [← e2, mem_generalizationPrime_iff hB M' h, e1]
      exact (hb.2 (M.point (x j)) (by rw [hD]; exact ⟨j, rfl⟩) (by rw [← e1]; exact point_le_of_specializes M' h)).2
  apply Set.Subset.antisymm
  · rintro f ⟨hf, n0, hn0⟩
    obtain ⟨a, rfl⟩ := (FunctionFieldModels.PullbackIdeal.mem_point_iff M').1 hf
    have hall : ∀ i : {i : Fin (q + N) // w ∈ L i}, r (emb i) ∣ a := by
      intro i
      obtain ⟨c, hc, hce⟩ := spanIn_subset_image_stalkToField M' w _ (spanIn_subset_image_stalkToField M' w _ (hin i)) hn0
      rw [← map_pow] at hce
      rw [stalkToField_injective M' w hce] at hc
      exact Ideal.mem_span_singleton.1 ((hQ i).mem_of_pow_mem n0 hc)
    obtain ⟨c, rfl⟩ : t ∣ a := finset_prod_dvd_of_prime_of_not_dvd (fun l => r (jj l)) (fun l => hp _) (fun l l' hl => hnd _ _ (hj.ne hl)) a
      (fun l => hall (qe.symm l)) Finset.univ
    refine ⟨hf, 1, ?_⟩
    rw [pow_one, map_mul, mul_comm]
    exact Submodule.smul_mem _ (⟨stalkToField M' w c, stalkToField_mem_point M' w c⟩ : R) (Submodule.subset_span rfl)
  · rintro f ⟨hf, n0, hn0⟩
    obtain ⟨c, hc⟩ := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncPrincipalIffRegularMonomial.mem_spanIn_singleton.1 hn0
    have hrad : t ∈ (stalkIdeal (P.comap ν) w).radical := by
      rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
      rintro Q ⟨hIQ, hQp⟩
      obtain ⟨y, h, rfl⟩ := hK.2.2.2.1 W w Q hQp
      obtain ⟨i, hyi⟩ := (hsupp y).1 ((mem_support_iff_stalkIdeal_le_generalizationPrime hK _ h).2 hIQ)
      have hwi : w ∈ L (Fin.castAdd N i) := by rw [hLl]; exact h.mem_closed (V i).isClosed hyi
      have h1 : stalkIdeal (Scheme.IdealSheafData.vanishingIdeal (L (Fin.castAdd N i))) w ≤ generalizationPrime h :=
        (hK.1 W _ w y h).1 (by rw [hLl]; exact hyi)
      have h3 : r (emb ⟨_, hwi⟩) ∈ generalizationPrime h := h1 ((hI ⟨_, hwi⟩).ge (Ideal.subset_span rfl))
      obtain ⟨c, hc⟩ := hdvd ⟨_, hwi⟩
      rw [hc]; exact Ideal.mul_mem_right _ _ h3
    obtain ⟨n1, hn1⟩ := hrad
    have hID : stalkToField M' w t ∈ Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.allDivisorsIdeal D R := by
      refine ⟨stalkToField_mem_point M' w t, fun O hO hle => ?_⟩
      rw [hD] at hO
      obtain ⟨j, rfl : M.point (x j) = O⟩ := hO
      have hj' := h2 j hle
      obtain ⟨η, h, e1, e2⟩ := hDmem j hj'
      refine ⟨hle (stalkToField_mem_point M' w t), ?_⟩
      rw [← e1, ← mem_generalizationPrime_iff hB M' h, e2]
      exact Ideal.mem_span_singleton.2 (hdvd ⟨_, hj'⟩)
    have hX : stalkToField M' w t ^ (n1 + 1) ∈ Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback M.pointSpace (M.idealOfSheaf P)) D R :=
      Submodule.subset_span ⟨stalkToField M' w (t ^ n1), by rw [hpull]; exact ⟨_, hn1, rfl⟩, stalkToField M' w t, hID, by
        rw [map_pow, pow_succ]⟩
    refine ⟨hf, n0 * (n1 + 1), ?_⟩
    rw [pow_mul, hc, mul_pow]
    have h3 := Submodule.smul_mem (Submodule.span R (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback M.pointSpace (M.idealOfSheaf P)) D R)) (c ^ (n1 + 1))
      (Submodule.subset_span hX)
    rw [Subalgebra.smul_def, smul_eq_mul, SubmonoidClass.coe_pow] at h3
    exact h3

end SncAlongStrictTransform

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.StalkGeneralization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves in
theorem isSncAtOfIsLSncAt_of_specAxioms (k : Type u) [CommRing k] [IsNoetherianRing k] (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.SpecAxioms k) : IsSncAtOfIsStrictNormalCrossingsFamilyAt k := by
  intro K _ _ S W _ _ M M' ν P N e hC hdom _ _ he hoff m D hD w hL
  obtain ⟨q, V, hV, hL⟩ := hL
  have hK := stalk_generalization_correspondence.{u}
  choose x hx using fun j => (he j).1
  obtain rfl : (fun j => M.point (x j)) = e := funext hx
  have hxP : ∀ j, x j ∉ P.support := fun j => notMemSupportOfOneMemIdeal_of_dominatesUniquePoint k (valuationRingDominatesUniquePoint k) K S M P (x j) (he j).2.2
  have h2 : ∀ j, M'.point w ≤ M.point (x j) →
      w ∈ strictTransforms ν (P.support : Set S) (fun j => closureOfPoint M (M.point (x j))) j := by
    intro j hle
    obtain ⟨η, h, -, hν⟩ := SncAlongStrictTransform.exists_specializes_point_eq_of_le hK hB M M' ν hdom (x j) w hle
    exact h.mem_closed isClosed_closure (subset_closure (SncAlongStrictTransform.mem_preimage_closureOfPoint_diff_support M ν P (x j) (hxP j) η hν))
  refine ⟨SncAlongStrictTransform.isSncAt_boundaryIdealWithDivisors_pullback hK hB M M' ν P hC hdom hoff x hxP D hD w V hV _ (fun i => Fin.append_left _ _ i)
    (fun j => Fin.append_right _ _ j) hL (fun j hle => ?_), h2⟩
  first
    | exact h2 j hle
    | (rw [Fin.append_right]; exact h2 j hle)
    | rw [Fin.append_right]

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ModelSchemeProperties
