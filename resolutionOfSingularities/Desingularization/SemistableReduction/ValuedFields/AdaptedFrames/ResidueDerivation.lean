import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.LiftDomain
open scoped NNReal
open MvPolynomial

universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.GoodReductionLifting
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] (K' : Subfield P)

noncomputable abbrev valuationPolyhedron (P : Type u) [NormedField P] [IsUltrametricDist P] := (NormedField.valuation (K := P)).valuationSubring

noncomputable def valuationInclusion : valuationField K' →+* valuationPolyhedron P where
  toFun a := ⟨((a : K') : P), mem_valuationSubring_iff_norm_le_one.2 (norm_uniformizer_pow K' a)⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

instance instIsLocalHomValuationInclusion : IsLocalHom (valuationInclusion K') where
  map_nonunit a ha := by
    rw [isUnit_iff_norm_eq_one] at ha ⊢
    exact ha

noncomputable def smallRadius : residue K' →+* residue P := IsLocalRing.ResidueField.map (valuationInclusion K')

lemma residue_epsilon (a : valuationField K') : smallRadius K' (IsLocalRing.residue _ a) = restrictScalars ((a : K') : P) := by
  rw [smallRadius, IsLocalRing.ResidueField.map_residue, ← residue_coe]; rfl

variable {K'} {M : ℕ} {x : Fin M → P} {I : Ideal (MvPolynomial (Fin M) (residue K'))}

noncomputable def chartMap (K' : Subfield P) (x : Fin M → P) : MvPolynomial (Fin M) (residue K') →+* residue P :=
  eval₂Hom (smallRadius K') fun a => restrictScalars (x a)

lemma ringHom_idealReduction (hI : descendedIdeal K' x I) (G : MvPolynomial (Fin M) (valuationField K')) :
    chartMap K' x (reduceIntegral K' G) = restrictScalars (evalIntegral K' x G) := by
  rw [evalIntegral, residue_eval₂ _ ((smallRadius K').comp (IsLocalRing.residue _)) (fun c => norm_uniformizer_pow K' c)
    (fun c => by simp [residue_epsilon]) x hI.1, chartMap, reduceIntegral, coe_eval₂Hom, eval₂_map]

lemma ringHom_ideal (hI : descendedIdeal K' x I) {Gb} (h : Gb ∈ I) : chartMap K' x Gb = 0 := by
  obtain ⟨G', hR, hlt⟩ := (hI.2 _).1 h
  obtain ⟨Gi, rfl, rfl⟩ := mem_integers_of_reduction K' hR
  rw [ringHom_idealReduction hI, residue_eq_zero_iff (norm_evalMod_le K' hI.1 Gi)]
  rwa [evalMod_eq_iff]

lemma representationRing.residue_eq (hI : descendedIdeal K' x I) {w : P} {W} (h : representationRing K' x I w W) : restrictScalars w = chartMap K' x W := by
  obtain ⟨hw, G, hG, hGI⟩ := h
  have h1 : chartMap K' x W = chartMap K' x (reduceIntegral K' G) := by
    rw [← sub_eq_zero, ← map_sub]; exact ringHom_ideal hI hGI
  rw [h1, ringHom_idealReduction hI]
  exact (residue_congr (norm_evalMod_le K' hI.1 G) hw hG).symm
end
section
variable {κ S : Type u} [Field κ] [CommRing S] {m : ℕ}

lemma evaluationMap_eval (γ : Matrix (Fin m) (Fin m) (Polynomial κ)) (ε : κ →+* S) (v : Fin m → S) (s : S)
    (Q : MvPolynomial (Fin m) κ) :
    Polynomial.eval₂ (eval₂Hom ε v) s (comparisonMap γ Q) = eval₂ ε (fun i => ∑ l, (γ i l).eval₂ ε s * v l) Q := by
  have key : ((Polynomial.eval₂RingHom (eval₂Hom ε v) s).comp (comparisonMap γ).toRingHom :
      MvPolynomial (Fin m) κ →+* S) = eval₂Hom ε (fun i => ∑ l, (γ i l).eval₂ ε s * v l) := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [subst_C]
    · intro a
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, subst_X,
        Polynomial.coe_eval₂RingHom, coe_eval₂Hom, eval₂_X]
      rw [Polynomial.eval₂_finsetSum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_map, coe_eval₂Hom, eval₂_X]
      congr 2
      ext c; simp
  exact congrArg (fun f => f Q) key

lemma ringHom_aeval {M : ℕ} (Φ : MvPolynomial (Fin M) κ →+* S) (ε : κ →+* S)
    (hε : ∀ c, Φ (C c) = ε c) (y : Fin m → MvPolynomial (Fin M) κ) (Q : MvPolynomial (Fin m) κ) :
    Φ (aeval y Q) = eval₂ ε (fun l => Φ (y l)) Q := by
  have key : (Φ.comp (aeval y).toRingHom : MvPolynomial (Fin m) κ →+* S) = eval₂Hom ε (fun l => Φ (y l)) := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [MvPolynomial.algebraMap_eq, hε]
    · intro a; simp
  exact congrArg (fun f => f Q) key
end
section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {K' : Subfield P} {M : ℕ} {x : Fin M → P}
  {I : Ideal (MvPolynomial (Fin M) (residue K'))} {CC : Subring P}
  {Cb : Subalgebra (residue K') (MvPolynomial (Fin M) (residue K'))} {F : CoordinateFrame I Cb}
  {γ : Matrix (Fin F.m) (Fin F.m) (Polynomial (residue K'))} (H : DomainHypotheses K' x I CC Cb F γ)
  (yt : Fin F.m → CC) (hy : ∀ l, representationRing K' x I (yt l : P) (F.y l))
include H hy

lemma DomainHypotheses.residue_derivation (z : CC) (hz : ‖(z : P)‖ ≤ 1) (Q : MvPolynomial (Fin F.m) (residue K'))
    (hQ : representationRing K' x I z (aeval F.y Q)) (m : ℕ) :
    restrictScalars (H.domain m z : P) = eval₂ (smallRadius K') (fun l => restrictScalars (yt l : P)) ((comparisonMap γ Q).coeff m) := by
  rw [(H.property z hz Q hQ m).residue_eq H.hI, ringHom_aeval (chartMap K' x) (smallRadius K') (fun c => by simp [chartMap])]
  congr 1; funext l; exact ((hy l).residue_eq H.hI).symm

lemma DomainHypotheses.sum_residue (z : CC) (hz : ‖(z : P)‖ ≤ 1) (Q : MvPolynomial (Fin F.m) (residue K'))
    (hQ : representationRing K' x I z (aeval F.y Q)) {s : P} (hs : ‖s‖ ≤ 1) (N : ℕ) (hN : (comparisonMap γ Q).natDegree < N) :
    restrictScalars (∑ m ∈ Finset.range N, (H.domain m z : P) * s ^ m) =
      eval₂ (smallRadius K') (fun i => ∑ l, (γ i l).eval₂ (smallRadius K') (restrictScalars s) * restrictScalars (yt l : P)) Q := by
  have hD : ∀ m, ‖(H.domain m z : P)‖ ≤ 1 := fun m => (H.property z hz Q hQ m).1
  rw [residue_sum _ _ fun m _ => norm_mul_le_one (hD m) (norm_pow_le_one hs m), ← evaluationMap_eval,
    Polynomial.eval₂_eq_sum_range' _ hN]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [residue_mul (hD m) (norm_pow_le_one hs m), residue_pow hs, H.residue_derivation yt hy z hz Q hQ m, coe_eval₂Hom]

theorem DomainHypotheses.residueAt_generator (z : CC →+* P) (hle : ∀ w : CC, ‖z w‖ ≤ ‖(w : P)‖) {s : P} (hs : ‖s‖ ≤ 1)
    (hz : residueAt H.domain s z) (i : Fin F.m) :
    restrictScalars (z (yt i)) = ∑ l, (γ i l).eval₂ (smallRadius K') (restrictScalars s) * restrictScalars (yt l : P) := by
  have hQ : representationRing K' x I (yt i : P) (aeval F.y (X i : MvPolynomial (Fin F.m) (residue K'))) := by
    rw [aeval_X]; exact hy i
  obtain ⟨M₀, hM₀⟩ := hz (yt i) (hy i).1
  set N := max M₀ ((comparisonMap γ (X i : MvPolynomial (Fin F.m) (residue K'))).natDegree + 1)
  have h1 := hM₀ N (le_max_left _ _)
  have hS : ‖∑ m ∈ Finset.range N, (H.domain m (yt i) : P) * s ^ m‖ ≤ 1 :=
    norm_sum_le_one _ _ fun m _ => norm_mul_le_one (H.property _ (hy i).1 _ hQ m).1 (norm_pow_le_one hs m)
  rw [(residue_eq_iff ((hle _).trans (hy i).1) hS).2 h1,
    H.sum_residue yt hy _ (hy i).1 _ hQ hs N (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)), eval₂_X]

lemma DomainHypotheses.lift_eq (z : CC →+* P) (hle : ∀ w : CC, ‖z w‖ ≤ ‖(w : P)‖)
    (hK : ∀ q : residue K', ∃ c : CC, representationRing K' x I (c : P) (C q) ∧ restrictScalars (z c) = smallRadius K' q)
    (Q : MvPolynomial (Fin F.m) (residue K')) : ∃ c : CC, representationRing K' x I (c : P) (aeval F.y Q) ∧
      restrictScalars (z c) = eval₂ (smallRadius K') (fun i => restrictScalars (z (yt i))) Q := by
  induction Q using MvPolynomial.induction_on with
  | C q =>
    obtain ⟨c, hc, hcz⟩ := hK q
    exact ⟨c, by rwa [aeval_C, MvPolynomial.algebraMap_eq], by rw [hcz, eval₂_C]⟩
  | add p q hp hq =>
    obtain ⟨c, hc, hcz⟩ := hp
    obtain ⟨d, hd, hdz⟩ := hq
    refine ⟨c + d, by push_cast; rw [map_add]; exact hc.add H.hI hd, ?_⟩
    rw [map_add, residue_add ((hle c).trans hc.1) ((hle d).trans hd.1), hcz, hdz, eval₂_add]
  | mul_X p i hp =>
    obtain ⟨c, hc, hcz⟩ := hp
    refine ⟨c * yt i, by push_cast; rw [map_mul, aeval_X]; exact hc.mul H.hI (hy i), ?_⟩
    rw [map_mul, residue_mul ((hle c).trans hc.1) ((hle _).trans (hy i).1), hcz, eval₂_mul, eval₂_X]

theorem DomainHypotheses.residueAt_coe (z : CC →+* P) (hle : ∀ w : CC, ‖z w‖ ≤ ‖(w : P)‖)
    (hK : ∀ q : residue K', ∃ c : CC, representationRing K' x I (c : P) (C q) ∧ restrictScalars (z c) = smallRadius K' q) {s : P} (hs : ‖s‖ ≤ 1)
    (hgen : ∀ i, restrictScalars (z (yt i)) = ∑ l, (γ i l).eval₂ (smallRadius K') (restrictScalars s) * restrictScalars (yt l : P)) : residueAt H.domain s z := by
  intro w hw
  obtain ⟨Q, hQ⟩ := H.exists_factor w hw
  refine ⟨(comparisonMap γ Q).natDegree + 1, fun N hN => ?_⟩
  obtain ⟨c, hc, hcz⟩ := H.lift_eq yt hy z hle hK Q
  have hS : ‖∑ m ∈ Finset.range N, (H.domain m w : P) * s ^ m‖ ≤ 1 :=
    norm_sum_le_one _ _ fun m _ => norm_mul_le_one (H.property _ hw _ hQ m).1 (norm_pow_le_one hs m)
  refine (residue_eq_iff ((hle w).trans hw) hS).1 ?_
  have hwc : restrictScalars (z w) = restrictScalars (z c) := by
    refine residue_congr ((hle w).trans hw) ((hle c).trans hc.1) ?_
    rw [← map_sub]
    exact lt_of_le_of_lt (hle _) (by push_cast; exact hQ.of_norm_sub_lt_one H.hI hc)
  rw [hwc, hcz, H.sum_residue yt hy w hw Q hQ hs N hN]
  congr 1; funext i; exact hgen i
end
end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.GoodReductionLifting
