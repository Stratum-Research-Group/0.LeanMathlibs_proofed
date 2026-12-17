import Foliation.AllRanks.Global.Stages.PresentationDatum

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace Foliation.AllRanks.Global.Stages.StageRestriction

open Resolution Presentation

variable {M : Type v} [CommRing M]

theorem act_single (Δ : DerivationDatum M) (i : Fin Δ.rank) (f : M) : Δ.action (Pi.single i 1) f = Δ.derivation i f := by
  simp [DerivationDatum.action, Pi.single_apply]

theorem commutator_of_anchor (Δ : DerivationDatum M)
    (h : ∀ a b f, Δ.action (Δ.bracket a b) f = Δ.action a (Δ.action b f) - Δ.action b (Δ.action a f))
    (i j : Fin Δ.rank) (f : M) : Δ.derivation i (Δ.derivation j f) - Δ.derivation j (Δ.derivation i f) = ∑ k, Δ.structConst i j k * Δ.derivation k f := by
  have := h (Pi.single i 1) (Pi.single j 1) f
  rw [act_single, act_single, act_single, act_single] at this
  rw [← this]
  have hb : Δ.bracket (Pi.single i 1) (Pi.single j 1) = fun k => Δ.structConst i j k := by
    funext k
    simp only [DerivationDatum.bracket, act_single]
    have h1 : ∀ (l : Fin Δ.rank), Δ.derivation l ((Pi.single j (1 : M) : Fin Δ.rank → M) k) = 0 := by
      intro l; rw [Pi.single_apply]; split_ifs <;> simp
    have h2 : ∀ (l : Fin Δ.rank), Δ.derivation l ((Pi.single i (1 : M) : Fin Δ.rank → M) k) = 0 := by
      intro l; rw [Pi.single_apply]; split_ifs <;> simp
    rw [h1, h2]
    simp [Pi.single_apply]
  rw [hb]
  rfl

lemma derivation_mul {L : Type v} [CommRing L] (D : IntDerivation L) (a b : L) :
    D (a * b) = a * D b + b * D a := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]

theorem derivation_localization_eq_zero {L : Type v} [CommRing L] [Algebra M L] (S : Submonoid M) [IsLocalization S L]
    (E : IntDerivation L) (hE : ∀ m, E (algebraMap M L m) = 0) (y : L) : E y = 0 := by
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective S y
  have hs : IsUnit (algebraMap M L s) := IsLocalization.map_units L s
  have key := IsLocalization.mk'_spec L a s
  have hl := derivation_mul E (IsLocalization.mk' L a s) (algebraMap M L (s : M))
  rw [key, hE, hE, mul_zero, zero_add] at hl
  exact (hs.mul_right_eq_zero).mp hl.symm

theorem baseChange_commutator {L : Type v} [CommRing L] (ι : M →+* L)
    (hext : ∀ E : IntDerivation L, (∀ m, E (ι m) = 0) → ∀ y, E y = 0)
    (Δ : DerivationDatum M) (hD : Δ.IsLieDatum) (Dh : Fin Δ.rank → IntDerivation L) (hc : Δ.CompatibleDerivations ι Dh) (i j : Fin Δ.rank)
    (f : L) : Dh i (Dh j f) - Dh j (Dh i f) = ∑ k, ι (Δ.structConst i j k) * Dh k f := by
  have hcm := commutator_of_anchor Δ hD.2.2
  have hc' : ∀ i f, Dh i (ι f) = ι (Δ.derivation i f) := hc
  let E : IntDerivation L := derivationOfLeibniz
    (fun g => Dh i (Dh j g) - Dh j (Dh i g) - ∑ k, ι (Δ.structConst i j k) * Dh k g)
    (fun a b => by simp only [map_add, mul_add, Finset.sum_add_distrib]; ring)
    (fun a b => by
      simp only [derivation_mul, map_add]
      have : ∑ k, ι (Δ.structConst i j k) * (a * Dh k b + b * Dh k a) =
          a * ∑ k, ι (Δ.structConst i j k) * Dh k b + b * ∑ k, ι (Δ.structConst i j k) * Dh k a := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun k _ => by ring)
      rw [this]; ring)
  have hE := hext E (fun m => by
    show Dh i (Dh j (ι m)) - Dh j (Dh i (ι m)) - ∑ k, ι (Δ.structConst i j k) * Dh k (ι m) = 0
    simp only [hc']
    rw [← map_sub, hcm, map_sum]
    simp only [map_mul, sub_self]) f
  simp only [E, derivationOfLeibniz_apply] at hE
  exact sub_eq_zero.mp hE

theorem isLieDatum_baseChange {L : Type v} [CommRing L] (ι : M →+* L)
    (hext : ∀ E : IntDerivation L, (∀ m, E (ι m) = 0) → ∀ y, E y = 0) (hN : IsNoetherianRing L)
    (Δ : DerivationDatum M) (hD : Δ.IsLieDatum) (Dh : Fin Δ.rank → IntDerivation L) (hc : Δ.CompatibleDerivations ι Dh) :
    (Δ.baseChange ι Dh).IsLieDatum := by
  refine ⟨hN, fun m hm => ?_, anchor_of_commutator _ (baseChange_commutator ι hext Δ hD Dh hc)⟩
  have := (hD.2.1 m hm).map ι
  simpa using this

theorem isAlgebraic_mul_inv {E : Type u} [Field E] (K : Subfield E) {x y : E} (hx : IsAlgebraic K x)
    (hy : IsAlgebraic K y) : IsAlgebraic K (x * y⁻¹) := by
  rw [isAlgebraic_iff_isIntegral] at hx hy ⊢
  exact hx.mul hy.inv

theorem etale_away_of_etale_away {M0 : Type v} [CommRing M0] (σ0 : M0 →+* M) (g0 h : M)
    (het : RingHom.Etale ((algebraMap M (Localization.Away g0)).comp σ0)) :
    RingHom.Etale ((algebraMap (Localization.Away h)
        (Localization.Away (algebraMap M (Localization.Away h) g0))).comp
          ((algebraMap M (Localization.Away h)).comp σ0)) := by
  let S1 := Localization.Away g0
  let L := Localization.Away h
  let T := Localization.Away (algebraMap M L g0)
  have hunit : IsUnit (((algebraMap L T).comp (algebraMap M L)) g0) :=
    IsLocalization.Away.algebraMap_isUnit (algebraMap M L g0)
  let ψ : S1 →+* T := IsLocalization.Away.lift g0 hunit
  letI : Algebra S1 T := ψ.toAlgebra
  haveI : IsScalarTower M S1 T := IsScalarTower.of_algebraMap_eq (fun x => by
    show algebraMap M T x = ψ (algebraMap M S1 x)
    rw [IsLocalization.Away.lift_eq]
    exact IsScalarTower.algebraMap_apply M L T x)
  haveI : IsLocalization.Away (algebraMap M S1 h) T := IsLocalization.Away.commutes S1 L T g0 h
  have hψ : ψ.Etale := RingHom.etale_algebraMap.mpr
    (Algebra.Etale.of_isLocalizationAway (algebraMap M S1 h))
  have hc := RingHom.Etale.stableUnderComposition _ _ het hψ
  have he : ψ.comp ((algebraMap M S1).comp σ0) =
      (algebraMap L T).comp ((algebraMap M L).comp σ0) := by
    ext x
    simp [ψ, IsLocalization.Away.lift_eq]
  rw [← he]; exact hc

end Foliation.AllRanks.Global.Stages.StageRestriction

namespace Foliation.AllRanks.Global.Stages

open Resolution Presentation StageRestriction

theorem initialStageIsStage : InitialStageIsStage.{u, v} := by
  intro E _ A B _ _ _ ρ n δ cT pi b jB hP hj D0 hD
  have hdat := presentationDatum_isLieDatum hP hD
  have hne : (jB.comp (MvPolynomial.aeval (R := A) b).toRingHom) (1 : MvPolynomial (Fin n) A) ≠ 0 := by
    simp
  refine ⟨hdat, ⟨rfl, 1, by simp, fun i f => ?_⟩, ?_, hne, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show algebraMap (MvPolynomial (Fin n) A) (Localization.Away (1 : MvPolynomial (Fin n) A)) (D0 i f) =
      ∑ j, (1 : Matrix (Fin (ρ + n)) (Fin (ρ + n)) (Localization.Away (1 : MvPolynomial (Fin n) A))) i j *
        algebraMap (MvPolynomial (Fin n) A) (Localization.Away (1 : MvPolynomial (Fin n) A)) (D0 j f)
    simp [Matrix.one_apply]
  · exact RingHom.FiniteType.id _
  · intro i f hf
    change f ∈ Ideal.map ((RingHom.id (MvPolynomial (Fin n) A)).comp MvPolynomial.C) pi at hf
    change D0 i f ∈ Ideal.map ((RingHom.id (MvPolynomial (Fin n) A)).comp MvPolynomial.C) pi
    rw [RingHom.id_comp] at hf ⊢
    exact presentationAction_mapsTo_map_pi hP hD i f hf
  · rfl
  · intro y hy
    have hy' : MvPolynomial.aeval b y = 0 := RingHom.mem_ker.mp hy
    refine RingHom.mem_ker.mpr ?_
    show jB (MvPolynomial.aeval b y) = 0
    rw [hy', map_zero]
  · intro m
    exact isAlgebraic_algebraMap (R := Subfield.closure (Set.range jB)) (A := E)
      ⟨_, Subfield.subset_closure ⟨_, rfl⟩⟩
  · refine ⟨1, fun h1 => hne (RingHom.mem_ker.mp h1), ?_⟩
    show RingHom.Etale ((algebraMap (MvPolynomial (Fin n) A)
      (Localization.Away (1 : MvPolynomial (Fin n) A))).comp (RingHom.id _))
    rw [RingHom.comp_id, RingHom.etale_algebraMap]
    exact Algebra.Etale.of_isLocalizationAway 1
  · intro y hy
    refine ⟨1, fun h1 => hne (RingHom.mem_ker.mp h1), ?_⟩
    have h1 : jB (MvPolynomial.aeval b y) = jB 0 := by
      rw [map_zero]; exact RingHom.mem_ker.mp hy
    have hy2 : y ∈ presentationKer (A := A) b := RingHom.mem_ker.mpr (hj h1)
    have e : (1 : (initialStage cT D0 b jB).M) * y = y := one_mul y
    rw [e]; exact hy2

theorem stageLocalizationIsStage : StageLocalizationIsStage.{u, v} := by
  intro E _ A B _ _ _ ρ n pi b jB D0 D hS h hh Dh hc
  obtain ⟨hdat, ⟨hr, g, hg, hgeq⟩, hft, hsp, hpi, hcomp, hR, halg, ⟨g0, hg0, het⟩, hloc⟩ := hS
  have hc' : ∀ i f, Dh i (algebraMap D.M (Localization.Away h) f) =
      algebraMap D.M (Localization.Away h) (D.Δ.derivation i f) := hc
  have hu : IsUnit (D.π h) := isUnit_iff_ne_zero.mpr hh
  have hπι : ∀ x, IsLocalization.Away.lift h (g := D.π) hu (algebraMap D.M (Localization.Away h) x)
      = D.π x := fun x => IsLocalization.Away.lift_eq h hu x
  have hpow : ∀ s ∈ Submonoid.powers h, D.π s ≠ 0 := by
    rintro s ⟨k, rfl⟩
    rw [map_pow]; exact pow_ne_zero _ hh
  have hmk : ∀ (a : D.M) (s : Submonoid.powers h),
      IsLocalization.Away.lift h (g := D.π) hu (IsLocalization.mk' (Localization.Away h) a s) * D.π s
        = D.π a := by
    intro a s
    have key := IsLocalization.mk'_spec (Localization.Away h) a s
    have := congrArg (IsLocalization.Away.lift h (g := D.π) hu) key
    rwa [map_mul, hπι, hπι] at this
  refine ⟨isLieDatum_baseChange _ (fun E hE y => derivation_localization_eq_zero (Submonoid.powers h) E hE y)
      (IsLocalization.isNoetherianRing (Submonoid.powers h) _ hdat.1) D.Δ hdat Dh hc,
    ⟨hr, g.map (Localization.awayMap (algebraMap D.M (Localization.Away h)) D.rootProduct), ?_, ?_⟩,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]; exact hg.map _
  · intro i f
    have e1 := congrArg (Localization.awayMap (algebraMap D.M (Localization.Away h)) D.rootProduct) (hgeq i f)
    rw [map_sum] at e1
    simp only [map_mul] at e1
    have hm : ∀ y : D.M, Localization.awayMap (algebraMap D.M (Localization.Away h)) D.rootProduct
        (algebraMap D.M (Localization.Away D.rootProduct) y) =
        algebraMap (Localization.Away h) (Localization.Away (algebraMap D.M (Localization.Away h) D.rootProduct))
          (algebraMap D.M (Localization.Away h) y) := fun y => IsLocalization.map_eq _ _
    simp only [hm] at e1
    rw [← hc'] at e1
    exact e1
  · show RingHom.FiniteType ((algebraMap D.M (Localization.Away h)).comp D.σ0)
    refine RingHom.FiniteType.comp ?_ hft
    exact RingHom.FiniteType.of_finitePresentation
      (RingHom.finitePresentation_algebraMap.mpr (IsLocalization.Away.finitePresentation h))
  · show IsLocalization.Away.lift h (g := D.π) hu (algebraMap D.M (Localization.Away h) D.rootProduct) ≠ 0
    rw [hπι]; exact hsp
  · intro i f hf
    refine derivation_mapsTo_map_ideal (((algebraMap D.M (Localization.Away h)).comp D.σ0).comp MvPolynomial.C) pi
      (Dh i) (fun x hx => ?_) f hf
    have h1 : D.Δ.derivation i (D.σ0 (MvPolynomial.C x)) ∈ pi.map (D.σ0.comp MvPolynomial.C) :=
      hpi i _ (Ideal.mem_map_of_mem (D.σ0.comp MvPolynomial.C) hx)
    have h2 := Ideal.mem_map_of_mem (algebraMap D.M (Localization.Away h)) h1
    rw [Ideal.map_map] at h2
    show Dh i (algebraMap D.M (Localization.Away h) (D.σ0 (MvPolynomial.C x))) ∈ _
    rw [hc']
    exact h2
  · show (IsLocalization.Away.lift h (g := D.π) hu).comp
      ((algebraMap D.M (Localization.Away h)).comp D.σ0) = _
    rw [← RingHom.comp_assoc, IsLocalization.Away.lift_comp, hcomp]
  · show D.Δ.ideal.map (algebraMap D.M (Localization.Away h)) ≤
      RingHom.ker (IsLocalization.Away.lift h (g := D.π) hu)
    rw [Ideal.map_le_iff_le_comap]
    intro x hx
    rw [Ideal.mem_comap, RingHom.mem_ker, hπι]
    exact hR hx
  · intro m
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers h) m
    have e := hmk a s
    have hs := hpow s s.2
    have : IsLocalization.Away.lift h (g := D.π) hu (IsLocalization.mk' (Localization.Away h) a s)
        = D.π a * (D.π s)⁻¹ := (eq_mul_inv_iff_mul_eq₀ hs).mpr e
    show IsAlgebraic _ (IsLocalization.Away.lift h (g := D.π) hu
      (IsLocalization.mk' (Localization.Away h) a s))
    rw [this]
    exact isAlgebraic_mul_inv _ (halg a) (halg s)
  · refine ⟨algebraMap D.M (Localization.Away h) g0, ?_, ?_⟩
    · rw [RingHom.mem_ker, hπι]; exact hg0
    · show RingHom.Etale ((algebraMap (Localization.Away h)
        (Localization.Away (algebraMap D.M (Localization.Away h) g0))).comp
          ((algebraMap D.M (Localization.Away h)).comp D.σ0))
      exact etale_away_of_etale_away D.σ0 g0 h het
  · intro y hy
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers h) y
    have e := hmk a s
    have hy0 : IsLocalization.Away.lift h (g := D.π) hu
        (IsLocalization.mk' (Localization.Away h) a s) = 0 := RingHom.mem_ker.mp hy
    rw [hy0, zero_mul] at e
    obtain ⟨u, hu', hua⟩ := hloc a (RingHom.mem_ker.mpr e.symm)
    refine ⟨algebraMap D.M (Localization.Away h) u, ?_, ?_⟩
    · rw [RingHom.mem_ker, hπι]; exact hu'
    · show algebraMap D.M (Localization.Away h) u * IsLocalization.mk' (Localization.Away h) a s ∈
        D.Δ.ideal.map (algebraMap D.M (Localization.Away h))
      rw [IsLocalization.mk'_eq_mul_mk'_one, ← mul_assoc, ← map_mul]
      exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ hua)

end Foliation.AllRanks.Global.Stages

end
