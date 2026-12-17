import Foliation.AllRanks.Global.Stages.PresentationEtaleBaseChange
import Foliation.AllRanks.Resolution.EtaleRestriction

noncomputable section

universe u v w

namespace Foliation.AllRanks.Global.Stages

open Resolution Stages MvPolynomial

set_option backward.isDefEq.respectTransparency false

section ext

variable {S T : Type*} [CommRing S] [CommRing T] [Algebra S T] [Algebra.FormallyEtale S T]

def extendDerivationFormallyEtale (D : IntDerivation S) : IntDerivation T :=
  (((LinearMap.liftBaseChange T ((Algebra.linearMap S T).comp D.liftKaehlerDifferential)).comp
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale ℤ S T).symm.toLinearMap)).compDer
    (KaehlerDifferential.D ℤ T)

theorem extendDerivationFormallyEtale_algebraMap (D : IntDerivation S) (s : S) : extendDerivationFormallyEtale (T := T) D (algebraMap S T s) = algebraMap S T (D s) := by
  have e := KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap ℤ S T s
  show (LinearMap.liftBaseChange T ((Algebra.linearMap S T).comp D.liftKaehlerDifferential))
    ((KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale ℤ S T).symm
      (KaehlerDifferential.D ℤ T (algebraMap S T s))) = _
  rw [e, LinearMap.liftBaseChange_tmul, one_smul, LinearMap.comp_apply,
    Derivation.liftKaehlerDifferential_comp_D]
  rfl

end ext

section tools

instance instFormallyEtaleLocalizationAway {M : Type*} [CommRing M] (t : M) : Algebra.FormallyEtale M (Localization.Away t) :=
  Algebra.FormallyEtale.of_isLocalization (Submonoid.powers t)

theorem derivation_comp_eq_of_eq_on_base_localization {P L N : Type*} [CommRing P] [CommRing L] [CommRing N] [Algebra P L]
    (Sm : Submonoid P) [IsLocalization Sm L] (σ : L →+* N) (E : IntDerivation N) (E' : IntDerivation L)
    (h : ∀ p, E (σ (algebraMap P L p)) = σ (E' (algebraMap P L p))) (x : L) :
    E (σ x) = σ (E' x) := by
  have hF := (isDerivationAlong_derivation_comp E σ).sub (isDerivationAlong_comp_derivation E' σ)
  have := hF.eq_zero_of_isLocalization Sm (fun p => sub_eq_zero.mpr (h p)) x
  exact sub_eq_zero.mp this

theorem isLieDatum_baseChange_localization {P L : Type*} [CommRing P] [CommRing L] [Algebra P L] (Sm : Submonoid P)
    [IsLocalization Sm L] (Δ : DerivationDatum P) (hΔ : Δ.IsLieDatum) (D' : Fin Δ.rank → IntDerivation L)
    (hc : Δ.CompatibleDerivations (algebraMap P L) D') (R' : Ideal L) :
    (⟨Δ.rank, D', fun i j k => algebraMap P L (Δ.structConst i j k), R'⟩ : DerivationDatum L).IsLieDatum := by
  haveI := hΔ.1
  refine ⟨IsLocalization.isNoetherianRing Sm L hΔ.1, ?_, ?_⟩
  · intro k hk
    have := (hΔ.2.1 k hk).map (algebraMap P L)
    simpa using this
  · refine Presentation.anchor_of_commutator _ (fun i j f => ?_)
    have hcomm := commutators_of_act_brk Δ hΔ.2.2
    have hF : Resolution.IsDerivationAlong (RingHom.id L) (fun x => D' i (D' j x) - D' j (D' i x) -
        ∑ k, algebraMap P L (Δ.structConst i j k) * D' k x) :=
      (isDerivationAlong_commutator (D' i) (D' j)).sub
        (isDerivationAlong_sum _ _ (fun k => (isDerivationAlong_derivation (D' k)).const_mul _))
    have h0 := hF.eq_zero_of_isLocalization Sm (fun p => by
      beta_reduce
      have e := congrArg (algebraMap P L) (hcomm i j p)
      simp only [map_sub, map_sum, map_mul] at e
      have hc' : ∀ i f, D' i (algebraMap P L f) = algebraMap P L (Δ.derivation i f) := hc
      simp only [hc']
      rw [e, sub_self]) f
    exact sub_eq_zero.mp h0

theorem ker_eq_map_ker_comp_localization {P L N : Type*} [CommRing P] [CommRing L] [CommRing N] [Algebra P L]
    (Sm : Submonoid P) [IsLocalization Sm L] (χ : L →+* N) :
    RingHom.ker χ = (RingHom.ker (χ.comp (algebraMap P L))).map (algebraMap P L) := by
  refine le_antisymm (fun x hx => ?_) ?_
  · rw [RingHom.mem_ker] at hx
    obtain ⟨⟨p, s⟩, hps⟩ := IsLocalization.mk'_surjective Sm x
    change IsLocalization.mk' L p s = x at hps
    subst hps
    have hp : algebraMap P L p = IsLocalization.mk' L p s * algebraMap P L s :=
      (IsLocalization.mk'_spec L p s).symm
    have hp0 : χ (algebraMap P L p) = 0 := by rw [hp, map_mul, hx, zero_mul]
    rw [IsLocalization.mk'_eq_mul_mk'_one]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (RingHom.mem_ker.mpr hp0))
  · rw [Ideal.map_le_iff_le_comap]
    intro p hp
    exact hp

theorem ker_polynomial_eval₂RingHom {M N : Type*} [CommRing M] [CommRing N] (ψ : M →+* N) (G : M) :
    RingHom.ker (Polynomial.eval₂RingHom ψ (ψ G)) =
      (RingHom.ker ψ).map Polynomial.C ⊔ Ideal.span {Polynomial.X - Polynomial.C G} := by
  apply le_antisymm
  · intro p hp
    have hsplit : p = (p - Polynomial.C (p.eval G)) + Polynomial.C (p.eval G) := by ring
    rw [hsplit]
    apply Ideal.add_mem
    · apply Ideal.mem_sup_right
      rw [Ideal.mem_span_singleton]
      exact Polynomial.X_sub_C_dvd_sub_C_eval
    · apply Ideal.mem_sup_left
      apply Ideal.mem_map_of_mem
      rw [RingHom.mem_ker, ← Polynomial.eval₂_at_apply]
      exact hp
  · refine sup_le ?_ ?_
    · rw [Ideal.map_le_iff_le_comap]
      intro r hr
      show Polynomial.eval₂ ψ (ψ G) (Polynomial.C r) = 0
      rw [Polynomial.eval₂_C]; exact hr
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      show Polynomial.eval₂ ψ (ψ G) (Polynomial.X - Polynomial.C G) = 0
      simp

end tools

section locnode

variable {T : Type u} [CommRing T]

def pDatumLocalization (D : PointedDatum.{u, v} T) (t : D.M) (ht : IsUnit (D.π t)) : PointedDatum.{u, v} T :=
  ⟨Localization.Away t, D.Δ.baseChange (algebraMap D.M (Localization.Away t)) (fun i => extendDerivationFormallyEtale (D.Δ.derivation i)),
    D.n, IsLocalization.Away.lift t ht⟩

theorem isBaseChangeMove_pDatumLocalization (D : PointedDatum.{u, v} T) (t : D.M) (ht : IsUnit (D.π t)) :
    IsBaseChangeMove D (pDatumLocalization D t ht) := by
  refine ⟨(algebraMap D.M (Localization.Away t) : D.M →+* Localization.Away t), rfl,
    (1 : Matrix (Fin D.Δ.rank) (Fin D.Δ.rank) (Localization.Away t)), by simp, ?_, rfl,
    by exact IsLocalization.Away.lift_comp (S := Localization.Away t) t ht, rfl⟩
  intro i f
  show extendDerivationFormallyEtale (T := Localization.Away t) (D.Δ.derivation (Fin.cast rfl i)) (algebraMap D.M (Localization.Away t) f) =
    ∑ j, (1 : Matrix (Fin D.Δ.rank) (Fin D.Δ.rank) (Localization.Away t)) i j *
      algebraMap D.M (Localization.Away t) (D.Δ.derivation j f)
  simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    if_true, Fin.cast_eq_self]
  exact extendDerivationFormallyEtale_algebraMap _ _

theorem ok_pDatumLocalization {D : PointedDatum.{u, v} T} (hD : D.IsDatumWithIdealInKer) (t : D.M) (ht : IsUnit (D.π t)) :
    (pDatumLocalization D t ht).IsDatumWithIdealInKer := by
  have h1 := isLieDatum_baseChange_localization (L := Localization.Away t) (Submonoid.powers t) D.Δ hD.1
    (fun i => extendDerivationFormallyEtale (D.Δ.derivation i)) (fun i f => extendDerivationFormallyEtale_algebraMap _ _) (D.Δ.ideal.map (algebraMap D.M (Localization.Away t)))
  refine ⟨h1, ?_⟩
  show D.Δ.ideal.map (algebraMap D.M (Localization.Away t)) ≤ RingHom.ker (IsLocalization.Away.lift t ht)
  rw [Ideal.map_le_iff_le_comap]
  intro x hx
  show IsLocalization.Away.lift t ht (algebraMap _ _ x) = 0
  rw [IsLocalization.Away.lift_eq]
  exact hD.2 hx

theorem isBaseChangeMove_of_compatible_hom {D D' : PointedDatum.{u, v} T} (σ : D.M →+* D'.M) (hr : D'.Δ.rank = D.Δ.rank)
    (hD : ∀ i f, D'.Δ.derivation (Fin.cast hr.symm i) (σ f) = σ (D.Δ.derivation i f)) (hR : D'.Δ.ideal = D.Δ.ideal.map σ)
    (hπ : D'.π.comp σ = D.π) (hn : D'.n = D.n) : IsBaseChangeMove D D' := by
  refine ⟨σ, hr, 1, by simp, ?_, hR, hπ, hn⟩
  intro i f
  simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  exact hD i f

end locnode

end Foliation.AllRanks.Global.Stages

end
