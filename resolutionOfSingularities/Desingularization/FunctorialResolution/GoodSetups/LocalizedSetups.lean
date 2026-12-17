import Desingularization.FunctorialResolution.GoodSetups.Definitions
import Desingularization.FunctorialResolution.GoodSetups.ReesLocalization.JetsUnderLocalization
import Desingularization.FunctorialResolution.GoodSetups.ReesLocalization.LocalizedReesSubalgebras
import Desingularization.FunctorialResolution.GoodSetups.ReesLocalization.Presentations
import Desingularization.FunctorialResolution.GroupoidSmoothness.JetPresentation.BigradedDataAndJets
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.FrobeniusPowerLifts
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.FrobeniusTruncationAndPresentation
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.JetsUnderLocalization.JetsUnderLocalization
namespace Desingularization.FunctorialResolution.GoodSetups.LocalizedSetups
universe u

section

theorem _root_.Desingularization.FunctorialResolution.GoodSetups.jetFields_localization : _root_.Desingularization.FunctorialResolution.GoodSetups.JetFieldsLocalize.{u} := by
  intro k _ _ p _ _ B KB _ _ _ _ _ QB hprime e m hm1 hmq J κ' w σV d τ t hJF f hf B' KB' _ _ _ _ _ _ _ φ QB' hBC
  have hJ := hJF.1
  have hPres := hJF.2.1
  have hκ' := hJF.2.2.1
  have hσ := hJF.2.2.2.1
  have hτ := hJF.2.2.2.2.1
  have ht := hJF.2.2.2.2.2.1
  have hτt := hJF.2.2.2.2.2.2
  have hφ := hBC.1
  have hI' : QB'.baseIdeal = QB.baseIdeal.map (algebraMap B B') := hBC.2.1
  obtain ⟨Φ, hΦ⟩ := hBC.2.2
  have hq : 1 ≤ p ^ e := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
  have hd : Disjoint (Submonoid.powers (σV f) : Set B) QB.baseIdeal := by
    rw [Set.disjoint_left]
    rintro _ ⟨n, rfl⟩ hn
    exact hf (hprime.mem_of_pow_mem n hn)
  have hprime' : QB'.baseIdeal.IsPrime := by
    rw [hI']
    exact IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers (σV f)) B' QB.baseIdeal hprime hd
  obtain ⟨κ'', hκ''⟩ := _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.exists_frobenius_power_lift k p B' QB'.baseIdeal e m hprime'.isRadical hmq
  have hIm : (QB.baseIdeal ^ m).map (algebraMap B B') ≤ QB'.baseIdeal ^ m := by rw [Ideal.map_pow, hI']
  let io : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k QB.baseIdeal (p ^ e) →ₐ[k] _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k QB'.baseIdeal (p ^ e) := _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.JetsUnderLocalization.powerSubringMap (k := k) QB.baseIdeal QB'.baseIdeal hI' (p ^ e)
  have io_pow : ∀ x : B, io ⟨_, _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.pow_mem_frobeniusPowerSubalgebra k QB.baseIdeal (p ^ e) x⟩ =
      ⟨_, _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.pow_mem_frobeniusPowerSubalgebra k QB'.baseIdeal (p ^ e) (algebraMap B B' x)⟩ := by
    intro x
    apply Subtype.ext
    show _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.JetsUnderLocalization.quotientMap (k := k) QB.baseIdeal QB'.baseIdeal hI' (Ideal.Quotient.mk QB.baseIdeal x ^ (p ^ e)) = _
    rw [map_pow, _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.JetsUnderLocalization.quotientMap_mk]
  have hκ : ∀ c, κ'' (io c) = Ideal.Quotient.mk _ (algebraMap B B' (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.quotientLift _ (κ' c))) := by
    have E : κ''.comp io = (Ideal.quotientMapₐ (QB'.baseIdeal ^ m) (IsScalarTower.toAlgHom k B B')
        (Ideal.map_le_iff_le_comap.1 hIm)).comp κ' := by
      apply _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.JetsUnderLocalization.powerSubring_algHom_ext
      intro x
      rw [AlgHom.comp_apply, AlgHom.comp_apply, io_pow, hκ'' (algebraMap B B' x), hκ' x,
        Ideal.quotient_map_mkₐ, Ideal.Quotient.mkₐ_eq_mk, IsScalarTower.coe_toAlgHom']
      simp only [map_pow]
    intro c
    have := congrArg (fun φ => φ c) E
    simp only [AlgHom.comp_apply] at this
    rw [this]
    conv_lhs => rw [← _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.JetsUnderLocalization.quotient_mk_lift _ (κ' c)]
    rfl
  have hfs : κ' f = Ideal.Quotient.mk _ (σV f) := (hσ f).symm
  have hfI : (f : B ⧸ QB.baseIdeal) = Ideal.Quotient.mk QB.baseIdeal (σV f) := by
    have hle : QB.baseIdeal ^ m ≤ QB.baseIdeal := Ideal.pow_le_self (by omega)
    have E : (Ideal.Quotient.factorₐ k hle).comp κ' = (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k QB.baseIdeal (p ^ e)).val := by
      apply _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.JetsUnderLocalization.powerSubring_algHom_ext
      intro x
      rw [AlgHom.comp_apply, hκ' x, Ideal.Quotient.factorₐ_apply_mk]
      simp
    have := congrArg (fun φ => φ f) E
    simp only [AlgHom.comp_apply, Subalgebra.coe_val] at this
    rw [← this, hfs, Ideal.Quotient.factorₐ_apply_mk]
  have hfu := _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.JetsUnderLocalization.isUnit_powerSubringMap (k := k) (σV f) QB.baseIdeal QB'.baseIdeal hI' (p ^ e) f hfI hq
  have hsurj := _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.JetsUnderLocalization.powerSubringMap_surjective_up_to_powers (k := k) (σV f) QB.baseIdeal QB'.baseIdeal hI' (p ^ e) f hfI
  have hinjι := _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.JetsUnderLocalization.powerSubringMap_injective (k := k) (σV f) QB.baseIdeal QB'.baseIdeal hI' (p ^ e) hf
  have hM := _root_.Desingularization.FunctorialResolution.GoodSetups.ReesLocalization.map_mem_of_mem φ QB QB' Φ hΦ
  have hspan := _root_.Desingularization.FunctorialResolution.GoodSetups.ReesLocalization.exists_pow_mul_eq_map_of_mem (σV f) φ hφ QB QB' Φ hΦ
  have hinj := _root_.Desingularization.FunctorialResolution.GoodSetups.ReesLocalization.exists_pow_smul_mem_of_map_mem (σV f) φ hφ QB QB' Φ hΦ m hI'
  let _ : Algebra (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k QB.baseIdeal (p ^ e)) (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k QB'.baseIdeal (p ^ e)) := io.toRingHom.toAlgebra
  have hloc : IsLocalization.Away f (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k QB'.baseIdeal (p ^ e)) :=
    _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.JetsUnderLocalization.isLocalizationAway_of_surjective_up_to_powers io.toRingHom f hfu (fun z => hsurj z) hinjι
  let σr : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k QB'.baseIdeal (p ^ e) →+* B' :=
    IsLocalization.Away.lift f (g := (algebraMap B B').comp σV.toRingHom)
      (IsLocalization.Away.algebraMap_isUnit (σV f))
  have hσr : ∀ c, σr (io c) = algebraMap B B' (σV c) := fun c =>
    IsLocalization.Away.lift_eq (S := _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k QB'.baseIdeal (p ^ e)) f _ c
  let σV' : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k QB'.baseIdeal (p ^ e) →ₐ[k] B' :=
    { σr with
      commutes' := fun r => by
        show σr (algebraMap k _ r) = algebraMap k B' r
        rw [← io.commutes r, hσr, σV.commutes, ← IsScalarTower.algebraMap_apply] }
  have hσ'io : ∀ c, σV' (io c) = algebraMap B B' (σV c) := hσr
  refine ⟨io, κ'', σV', ?_, hσ'io, ?_, ?_, hκ'', ?_, ?_, ?_, ?_⟩
  · intro x
    rw [io_pow]
    exact (map_pow _ _ _).symm
  · exact _root_.Desingularization.FunctorialResolution.GoodSetups.ReesLocalization.isJetOf_localization (σV f) φ hφ QB QB' (p ^ e) m κ' κ'' io hκ hIm hM f hfs hfu hsurj hspan
      (fun ν x hx h => hinj ν x hx h) J w hJ
  · exact _root_.Desingularization.FunctorialResolution.GoodSetups.ReesLocalization.presented_localization (σV f) φ hφ QB QB' Φ hΦ J.degreeBound hPres
  · have E : (Ideal.Quotient.mk (QB'.baseIdeal ^ m)).comp σr = κ''.toRingHom := by
      refine IsLocalization.ringHom_ext (Submonoid.powers f) (RingHom.ext fun c => ?_)
      show Ideal.Quotient.mk (QB'.baseIdeal ^ m) (σr (io c)) = κ'' (io c)
      rw [hσr, hκ, Ideal.Quotient.eq]
      apply hIm
      rw [← map_sub]
      apply Ideal.mem_map_of_mem
      rw [← Ideal.Quotient.eq, _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.JetsUnderLocalization.quotient_mk_lift, hσ]
    intro c
    exact RingHom.congr_fun E c
  · have e1 : (MvPolynomial.aeval (R := k) fun i => io (τ i)).toRingHom =
        io.toRingHom.comp (MvPolynomial.aeval (R := k) τ).toRingHom := by
      rw [← MvPolynomial.comp_aeval]
      rfl
    show RingHom.Etale (MvPolynomial.aeval (R := k) fun i => io (τ i)).toRingHom
    rw [e1]
    exact RingHom.Etale.stableUnderComposition _ _ hτ
      (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.JetsUnderLocalization.powerSubringMap_etale (k := k) (σV f) QB.baseIdeal QB'.baseIdeal hI' (p ^ e) f hfI hf hq)
  · have e1 : (MvPolynomial.aeval (fun i => Ideal.Quotient.mk QB'.baseIdeal (algebraMap B B' (t i))) :
        MvPolynomial (Fin d) k →ₐ[k] B' ⧸ QB'.baseIdeal).toRingHom =
        (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.JetsUnderLocalization.quotientMap (k := k) QB.baseIdeal QB'.baseIdeal hI').toRingHom.comp
          (MvPolynomial.aeval (fun i => Ideal.Quotient.mk QB.baseIdeal (t i)) :
            MvPolynomial (Fin d) k →ₐ[k] B ⧸ QB.baseIdeal).toRingHom := by
      have e2 : (fun i => Ideal.Quotient.mk QB'.baseIdeal (algebraMap B B' (t i))) =
          fun i => _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.JetsUnderLocalization.quotientMap (k := k) QB.baseIdeal QB'.baseIdeal hI' (Ideal.Quotient.mk QB.baseIdeal (t i)) := rfl
      rw [e2, ← MvPolynomial.comp_aeval]
      rfl
    rw [e1]
    exact RingHom.Etale.stableUnderComposition _ _ ht (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.JetsUnderLocalization.quotientMap_etale (k := k) (σV f) QB.baseIdeal QB'.baseIdeal hI' hf)
  · intro i
    show io (τ i) = _
    rw [hτt i, io_pow]

end

end Desingularization.FunctorialResolution.GoodSetups.LocalizedSetups
