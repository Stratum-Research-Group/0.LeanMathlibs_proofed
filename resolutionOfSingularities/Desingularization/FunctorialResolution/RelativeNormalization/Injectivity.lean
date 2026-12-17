import Desingularization.FunctorialResolution.Ingredients.CartierNormalizationProperties
import Desingularization.FunctorialResolution.NormalizationExistence.SectionsOfNormalization
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial

universe u

namespace Desingularization.FunctorialResolution.RelativeNormalization

open Desingularization.FunctorialResolution.Ingredients

private theorem isReduced_of_isNormalScheme_aux {N : Scheme.{u}} (hN : IsNormalScheme N) :
    IsReduced N := by
  haveI : ∀ x : N, _root_.IsReduced (N.presheaf.stalk x) := fun x => by
    haveI := (hN x).1
    infer_instance
  exact isReduced_of_isReduced_stalk N

private theorem eq_zero_of_basicOpen_inf_dense {Y : Scheme.{u}} [IsReduced Y] {V D : Y.Opens}
    (hD : Dense (D : Set Y)) (s : Γ(Y, V)) (h : Y.basicOpen s ⊓ D = ⊥) : s = 0 := by
  apply eq_zero_of_basicOpen_eq_bot
  by_contra hne
  obtain ⟨y, hy⟩ : (Y.basicOpen s : Set Y).Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro h'
    exact hne (TopologicalSpace.Opens.ext (by simpa using h'))
  obtain ⟨z, hz1, hz2⟩ := hD.inter_open_nonempty _ (Y.basicOpen s).isOpen ⟨y, hy⟩
  have hz : z ∈ Y.basicOpen s ⊓ D := ⟨hz1, hz2⟩
  rw [h] at hz
  exact hz

private theorem exists_preimage_of_isIso_restrict_aux {X N : Scheme.{u}} (τ : X ⟶ N) {U : N.Opens}
    [IsIso (τ ∣_ U)] {y : N} (hy : y ∈ U) : ∃ x : X, τ.base x = y := by
  obtain ⟨x', hx'⟩ : ∃ x', (τ ∣_ U).base x' = ⟨y, hy⟩ :=
    ⟨(inv (τ ∣_ U)).base ⟨y, hy⟩, by
      have h := Scheme.Hom.comp_apply (inv (τ ∣_ U)) (τ ∣_ U) ⟨y, hy⟩
      rw [IsIso.inv_hom_id] at h
      exact h.symm⟩
  refine ⟨(τ ⁻¹ᵁ U).ι.base x', ?_⟩
  have h := congrArg (fun g => g.base x') (morphismRestrict_ι τ U)
  simp only [Scheme.Hom.comp_apply] at h
  rw [← h, hx']
  rfl

theorem app_injective {X N : Scheme.{u}} [IsLocallyNoetherian N] (τ : X ⟶ N) (hN : IsNormalScheme N)
    (U : N.Opens) (hUd : Dense (U : Set N)) [IsIso (τ ∣_ U)] (W : N.affineOpens) :
    Function.Injective (τ.app W.1) := by
  haveI := isReduced_of_isNormalScheme_aux hN
  intro s t hst
  rw [← sub_eq_zero] at hst ⊢
  rw [← map_sub] at hst
  set r := s - t
  apply eq_zero_of_basicOpen_inf_dense hUd r
  rw [eq_bot_iff]
  rintro y ⟨hy1, hy2⟩
  obtain ⟨x, rfl⟩ := exists_preimage_of_isIso_restrict_aux τ hy2
  have hx : x ∈ τ ⁻¹ᵁ N.basicOpen r := hy1
  rw [Scheme.preimage_basicOpen] at hx
  have h0 : (τ.app W.1).hom r = 0 := hst
  rw [h0, Scheme.basicOpen_zero] at hx
  exact hx

private theorem app_surjective_of_le_aux {X N : Scheme.{u}} (τ : X ⟶ N) {U V : N.Opens}
    [IsIso (τ ∣_ U)] (h : V ≤ U) : Function.Surjective (τ.app V) := by
  have e : U.ι ''ᵁ (U.ι ⁻¹ᵁ V) = V := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
    exact inf_eq_right.mpr h
  have hiso : IsIso ((τ ∣_ U).app (U.ι ⁻¹ᵁ V)) := inferInstance
  rw [morphismRestrict_app] at hiso
  have key : ∀ {A B : X.Opens} (p : A = B), IsIso (X.presheaf.map (eqToHom p).op) := fun p => by
    subst p
    simp only [eqToHom_refl, op_id, Functor.map_id]
    infer_instance
  have h2 : IsIso (τ.app (U.ι ''ᵁ (U.ι ⁻¹ᵁ V))) :=
    @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ (key _) hiso
  rw [e] at h2
  exact (ConcreteCategory.bijective_of_isIso (τ.app V)).2

private theorem exists_mem_basicOpen_of_nonZeroDivisor_aux {N : Scheme.{u}} [IsReduced N]
    {W : N.Opens} (hW : IsAffineOpen W) (f : Γ(N, W)) (hf : f ∈ nonZeroDivisors Γ(N, W))
    (y : N) (hy : y ∈ W) (S : Set N) (hS : IsOpen S) (hyS : y ∈ S) :
    ∃ y₂ ∈ S, y₂ ∈ N.basicOpen f := by
  obtain ⟨g, hgle, hyg⟩ := hW.exists_basicOpen_le (V := ⟨S, hS⟩) ⟨y, hyS⟩ hy
  by_contra hne
  simp only [not_exists, not_and] at hne
  have h0 : g * f = 0 := by
    apply eq_zero_of_basicOpen_eq_bot
    rw [Scheme.basicOpen_mul, eq_bot_iff]
    rintro z ⟨hz1, hz2⟩
    exact hne z (hgle hz1) hz2
  have hg0 : g = 0 := (mul_right_mem_nonZeroDivisors_eq_zero_iff hf).mp h0
  rw [hg0, Scheme.basicOpen_zero] at hyg
  exact hyg

private theorem exists_nonZeroDivisor_basicOpen_le_aux {N : Scheme.{u}} [IsReduced N]
    {W : N.Opens} (hW : IsAffineOpen W) [IsNoetherianRing Γ(N, W)] (U : N.Opens)
    (hUd : Dense (U : Set N)) :
    ∃ f : Γ(N, W), N.basicOpen f ≤ U ∧ f ∈ nonZeroDivisors Γ(N, W) := by
  classical
  let J : Ideal Γ(N, W) := ⨅ (y : N) (hy : y ∈ W) (_ : y ∉ U),
    Ideal.comap (N.presheaf.germ W y hy).hom (IsLocalRing.maximalIdeal _)
  have hJ : ∀ g, g ∈ J ↔ N.basicOpen g ≤ U := by
    intro g
    simp only [J, Ideal.mem_iInf, Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    constructor
    · intro h z hz
      by_contra hzU
      exact h z (N.basicOpen_le g hz) hzU ((N.mem_basicOpen g z _).mp hz)
    · intro h z hzW hzU hu
      exact hzU (h ((N.mem_basicOpen g z hzW).mpr hu))
  have hnot : ¬ ((J : Set Γ(N, W)) ⊆
      ⋃ p ∈ associatedPrimes Γ(N, W) Γ(N, W), (p : Set Γ(N, W))) := by
    rw [Ideal.subset_union_prime_finite (associatedPrimes.finite _ _) ⊥ ⊥
      (fun p hp _ _ => hp.1)]
    rintro ⟨p, ⟨hprime, x, hx⟩, hJp⟩
    have hx0 : x ≠ 0 := by
      rintro rfl
      apply hprime.ne_top
      rw [hx, Ideal.radical_eq_top, eq_top_iff]
      intro r _
      rw [Submodule.mem_colon_singleton, smul_zero]
      exact Submodule.zero_mem _
    have hxb : N.basicOpen x ≠ ⊥ := fun h => hx0 (eq_zero_of_basicOpen_eq_bot x h)
    obtain ⟨z, hz⟩ : (N.basicOpen x : Set N).Nonempty := by
      rw [Set.nonempty_iff_ne_empty]
      intro h'
      exact hxb (TopologicalSpace.Opens.ext (by simpa using h'))
    obtain ⟨z', hz'x, hz'U⟩ := hUd.inter_open_nonempty _ (N.basicOpen x).isOpen ⟨z, hz⟩
    obtain ⟨g, hgle, hz'g⟩ := hW.exists_basicOpen_le (V := N.basicOpen x ⊓ U) ⟨z', hz'x, hz'U⟩
      (N.basicOpen_le x hz'x)
    have hgJ : g ∈ J := (hJ g).mpr (hgle.trans inf_le_right)
    have hgp : g ∈ p := hJp hgJ
    rw [hx] at hgp
    obtain ⟨k, hk⟩ := hgp
    rw [Submodule.mem_colon_singleton, Submodule.mem_bot, smul_eq_mul] at hk
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · exact hx0 (by simpa using hk)
    have hgx : g ^ k * x = 0 := hk
    have hz' : z' ∈ N.basicOpen (g ^ k * x) := by
      rw [Scheme.basicOpen_mul, Scheme.basicOpen_pow _ _ hkpos]
      exact ⟨hz'g, (hgle hz'g).1⟩
    rw [hgx, Scheme.basicOpen_zero] at hz'
    exact hz'
  rw [Set.not_subset] at hnot
  obtain ⟨f, hfJ, hf⟩ := hnot
  refine ⟨f, (hJ f).mp hfJ, ?_⟩
  rw [biUnion_associatedPrimes_eq_compl_nonZeroDivisors] at hf
  simpa using hf

private theorem eq_zero_of_pow_mul_eq_zero_aux {X N : Scheme.{u}} [IsReduced X] [IsReduced N]
    (τ : X ⟶ N) {U : N.Opens} [IsIso (τ ∣_ U)] (hXd : Dense ((τ ⁻¹ᵁ U : X.Opens) : Set X))
    {W : N.Opens} (hW : IsAffineOpen W) (f : Γ(N, W)) (hf : f ∈ nonZeroDivisors Γ(N, W))
    (w : Γ(X, τ ⁻¹ᵁ W)) (K : ℕ) (hw : (τ.app W).hom f ^ K * w = 0) : w = 0 := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · simpa using hw
  apply eq_zero_of_basicOpen_inf_dense hXd w
  rw [eq_bot_iff]
  rintro x ⟨hxw, hxU⟩
  exfalso
  have hj : IsOpenImmersion ((τ ⁻¹ᵁ U).ι ≫ τ) := by
    rw [← morphismRestrict_ι]
    infer_instance
  let x' : (τ ⁻¹ᵁ U : X.Opens) := ⟨x, hxU⟩
  let O : Set (τ ⁻¹ᵁ U : X.Opens) := (τ ⁻¹ᵁ U).ι.base ⁻¹' (X.basicOpen w : Set X)
  have hO : IsOpen O := (X.basicOpen w).isOpen.preimage (τ ⁻¹ᵁ U).ι.continuous
  have hOim : IsOpen (((τ ⁻¹ᵁ U).ι ≫ τ).base '' O) :=
    ((τ ⁻¹ᵁ U).ι ≫ τ).isOpenEmbedding.isOpenMap O hO
  have hyW : τ.base x ∈ W := X.basicOpen_le w hxw
  have hy : τ.base x ∈ ((τ ⁻¹ᵁ U).ι ≫ τ).base '' O := ⟨x', hxw, rfl⟩
  obtain ⟨y₂, ⟨x₂, hx₂O, rfl⟩, hy₂f⟩ :=
    exists_mem_basicOpen_of_nonZeroDivisor_aux hW f hf (τ.base x) hyW _ hOim hy
  have h1 : (τ ⁻¹ᵁ U).ι.base x₂ ∈ X.basicOpen ((τ.app W).hom f) := by
    rw [← Scheme.preimage_basicOpen]
    exact hy₂f
  have h2 : (τ ⁻¹ᵁ U).ι.base x₂ ∈ X.basicOpen ((τ.app W).hom f ^ K * w) := by
    rw [Scheme.basicOpen_mul, Scheme.basicOpen_pow _ _ hK]
    exact ⟨h1, hx₂O⟩
  rw [hw, Scheme.basicOpen_zero] at h2
  exact h2

private theorem exists_pow_mul_eq_app_aux {X N : Scheme.{u}} (τ : X ⟶ N) [QuasiCompact τ]
    {U : N.Opens} [IsIso (τ ∣_ U)] {W : N.Opens} (hW : IsAffineOpen W) (f : Γ(N, W))
    (hfU : N.basicOpen f ≤ U) (b : Γ(X, τ ⁻¹ᵁ W)) :
    ∃ (n : ℕ) (a : Γ(N, W)), (τ.app W).hom f ^ n * b = (τ.app W).hom a := by
  classical
  haveI := hW.isLocalization_basicOpen f
  have hDW : N.basicOpen f ≤ W := N.basicOpen_le f
  let resX := X.presheaf.map ((TopologicalSpace.Opens.map τ.base).map (homOfLE hDW)).op
  obtain ⟨c, hc⟩ := app_surjective_of_le_aux τ hfU (resX.hom b)
  obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj (Submonoid.powers f) c
  obtain ⟨m, hm⟩ := s.2
  have nat : ∀ r : Γ(N, W), (τ.app (N.basicOpen f)).hom
      (algebraMap Γ(N, W) Γ(N, N.basicOpen f) r) = resX.hom ((τ.app W).hom r) := by
    intro r
    have h := congrArg (fun g => g.hom r) (τ.naturality (homOfLE hDW).op)
    simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h
    exact h
  have hs' := congrArg (τ.app (N.basicOpen f)).hom hs
  simp only [map_mul] at hs'
  rw [← hm, map_pow, map_pow, nat, nat, hc] at hs'
  have h1 : resX.hom ((τ.app W).hom f ^ m * b - (τ.app W).hom a) = 0 := by
    rw [map_sub, map_mul, map_pow, ← hs', mul_comm, sub_self]
  have hcpt : IsCompact (τ ⁻¹ᵁ W : X.Opens).carrier :=
    QuasiCompact.isCompact_preimage (f := τ) _ W.isOpen hW.isCompact
  have hle : X.basicOpen ((τ.app W).hom f) ≤ τ ⁻¹ᵁ N.basicOpen f :=
    (Scheme.preimage_basicOpen τ f).ge
  obtain ⟨j, hj⟩ := exists_pow_mul_eq_zero_of_res_basicOpen_eq_zero_of_isCompact X hcpt
    ((τ.app W).hom f ^ m * b - (τ.app W).hom a) ((τ.app W).hom f) (by
      have e : (((τ.app W).hom f ^ m * b - (τ.app W).hom a) |_ X.basicOpen ((τ.app W).hom f)) = (X.presheaf.map (homOfLE hle).op).hom
            (resX.hom ((τ.app W).hom f ^ m * b - (τ.app W).hom a)) := by
        rw [← CommRingCat.comp_apply, ← Functor.map_comp]
        rfl
      rw [e, h1, map_zero])
  refine ⟨j + m, f ^ j * a, ?_⟩
  rw [map_mul, map_pow, pow_add]
  linear_combination hj

private theorem exists_pow_mul_eq_aux {N : Scheme.{u}} (hN : IsNormalScheme N) {W : N.Opens}
    (hW : IsAffineOpen W) (f : Γ(N, W)) (hf : f ∈ nonZeroDivisors Γ(N, W)) (n : ℕ)
    (a : Γ(N, W)) (p : Polynomial Γ(N, W)) (hp : p.Monic)
    (h : a ^ p.natDegree + ∑ i ∈ Finset.range p.natDegree,
      p.coeff i * f ^ (n * (p.natDegree - i)) * a ^ i = 0) :
    ∃ y, f ^ n * y = a := by
  classical
  let I : Ideal Γ(N, W) := (Ideal.span {f ^ n}).colon {a}
  have hI : ∀ r, r ∈ I ↔ ∃ y, f ^ n * y = r * a := by
    intro r
    rw [Submodule.mem_colon_singleton, smul_eq_mul, Ideal.mem_span_singleton']
    constructor
    · rintro ⟨y, hy⟩
      exact ⟨y, by rw [mul_comm, hy]⟩
    · rintro ⟨y, hy⟩
      exact ⟨y, by rw [mul_comm, hy]⟩
  have hloc : ∀ z ∈ W, ∃ r ∈ I, z ∈ N.basicOpen r := by
    intro z hz
    obtain ⟨y, rfl⟩ : ∃ y : W, (y : N) = z := ⟨⟨z, hz⟩, rfl⟩
    haveI := hW.isLocalization_stalk y
    haveI : IsDomain (N.presheaf.stalk y) := (hN y).1
    haveI : IsIntegrallyClosed (N.presheaf.stalk y) := (hN y).2
    let P := (hW.primeIdealOf y).asIdeal
    let g := algebraMap Γ(N, W) (N.presheaf.stalk y)
    let K := FractionRing (N.presheaf.stalk y)
    have hgf : g f ≠ 0 := by
      intro h0
      obtain ⟨⟨s, hs⟩, hsf⟩ := (IsLocalization.map_eq_zero_iff P.primeCompl _ f).mp h0
      have hs0 : s = 0 := (mul_right_mem_nonZeroDivisors_eq_zero_iff hf).mp hsf
      exact hs (hs0 ▸ P.zero_mem)
    let G := (algebraMap (N.presheaf.stalk y) K).comp g
    have hGf : G f ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective (N.presheaf.stalk y) K)).mpr hgf
    let u : K := G f ^ n
    have hu : u ≠ 0 := pow_ne_zero _ hGf
    let x : K := G a / u
    have hxu : x * u = G a := div_mul_cancel₀ _ hu
    have hint : IsIntegral (N.presheaf.stalk y) x := by
      refine ⟨p.map g, hp.map g, ?_⟩
      rw [Polynomial.eval₂_map]
      have hev : p.eval₂ ((algebraMap (N.presheaf.stalk y) K).comp g) x =
          x ^ p.natDegree + ∑ i ∈ Finset.range p.natDegree, G (p.coeff i) * x ^ i := by
        conv_lhs => rw [hp.as_sum]
        simp [Polynomial.eval₂_finsetSum, G]
      rw [hev]
      apply mul_left_cancel₀ (pow_ne_zero p.natDegree hu)
      have hG := congrArg G h
      rw [map_zero] at hG
      rw [mul_zero, ← hG]
      simp only [map_add, map_sum, map_mul, map_pow, ← hxu]
      rw [mul_add, Finset.mul_sum]
      congr 1
      · ring
      · apply Finset.sum_congr rfl
        intro i hi
        have hi' : i ≤ p.natDegree := (Finset.mem_range.mp hi).le
        rw [pow_mul]
        calc u ^ p.natDegree * (G (p.coeff i) * x ^ i)
            = (u ^ (p.natDegree - i) * u ^ i) * (G (p.coeff i) * x ^ i) := by
              rw [← pow_add, Nat.sub_add_cancel hi']
          _ = G (p.coeff i) * (G f ^ n) ^ (p.natDegree - i) * (x * u) ^ i := by ring
    obtain ⟨r₀, hr₀⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
    have hr₀' : r₀ * g f ^ n = g a := by
      apply IsFractionRing.injective (N.presheaf.stalk y) K
      rw [map_mul, map_pow, hr₀]
      exact hxu
    obtain ⟨⟨a₁, s⟩, hs⟩ := IsLocalization.surj P.primeCompl r₀
    have h2 : g (a₁ * f ^ n) = g (s * a) := by
      rw [map_mul, map_mul, ← hs, map_pow, ← hr₀']
      ring
    obtain ⟨t, ht⟩ := (IsLocalization.eq_iff_exists P.primeCompl (N.presheaf.stalk y)).mp h2
    refine ⟨t * s, (hI _).mpr ⟨t * a₁, by linear_combination ht⟩, ?_⟩
    rw [N.mem_basicOpen _ _ hz]
    exact IsLocalization.map_units (N.presheaf.stalk y)
      (⟨t * s, P.primeCompl.mul_mem t.2 s.2⟩ : P.primeCompl)
  have htop : I = ⊤ := by
    rw [← Ideal.span_eq I, ← hW.self_le_iSup_basicOpen_iff]
    intro z hz
    obtain ⟨r, hrI, hzr⟩ := hloc z hz
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨r, hrI⟩, hzr⟩
  have h1 : (1 : Γ(N, W)) ∈ I := by
    rw [htop]
    trivial
  obtain ⟨y, hy⟩ := (hI 1).mp h1
  exact ⟨y, by rw [hy, one_mul]⟩

theorem mem_range_of_isIntegralElem {X N : Scheme.{u}} [IsReduced X] [IsLocallyNoetherian N] (τ : X ⟶ N)
    [QuasiCompact τ] [QuasiSeparated τ] (hN : IsNormalScheme N) (U : N.Opens) (hUd : Dense (U : Set N))
    [IsIso (τ ∣_ U)] (hXd : Dense ((τ ⁻¹ᵁ U : X.Opens) : Set X)) (W : N.affineOpens)
    (b : Γ(X, τ ⁻¹ᵁ W.1)) (hb : (τ.app W.1).hom.IsIntegralElem b) : ∃ d, τ.app W.1 d = b := by
  classical
  haveI : IsReduced N := isReduced_of_isNormalScheme_aux hN
  haveI : IsNoetherianRing Γ(N, W.1) := IsLocallyNoetherian.component_noetherian W
  obtain ⟨f, hfU, hf⟩ := exists_nonZeroDivisor_basicOpen_le_aux W.2 U hUd
  have hinj : Function.Injective (τ.app W.1).hom := app_injective τ hN U hUd W
  obtain ⟨n, a, hna⟩ := exists_pow_mul_eq_app_aux τ W.2 f hfU b
  obtain ⟨p, hpm, hpb⟩ := hb
  have hev : p.eval₂ (τ.app W.1).hom b = b ^ p.natDegree +
      ∑ i ∈ Finset.range p.natDegree, (τ.app W.1).hom (p.coeff i) * b ^ i := by
    conv_lhs => rw [hpm.as_sum]
    simp [Polynomial.eval₂_finsetSum]
  have hpoly : a ^ p.natDegree + ∑ i ∈ Finset.range p.natDegree,
      p.coeff i * f ^ (n * (p.natDegree - i)) * a ^ i = 0 := by
    apply hinj
    rw [map_zero]
    simp only [map_add, map_sum, map_mul, map_pow, ← hna]
    have key : ∀ i ∈ Finset.range p.natDegree,
        (τ.app W.1).hom (p.coeff i) * (τ.app W.1).hom f ^ (n * (p.natDegree - i)) *
          ((τ.app W.1).hom f ^ n * b) ^ i =
        (τ.app W.1).hom f ^ (n * p.natDegree) * ((τ.app W.1).hom (p.coeff i) * b ^ i) := by
      intro i hi
      have hi' : i ≤ p.natDegree := (Finset.mem_range.mp hi).le
      have e : (τ.app W.1).hom f ^ (n * (p.natDegree - i)) * (τ.app W.1).hom f ^ (n * i) =
          (τ.app W.1).hom f ^ (n * p.natDegree) := by
        rw [← pow_add, ← mul_add, Nat.sub_add_cancel hi']
      rw [← e, mul_pow, ← pow_mul]
      ring
    rw [Finset.sum_congr rfl key, ← Finset.mul_sum, mul_pow, ← pow_mul, ← mul_add, ← hev, hpb,
      mul_zero]
  obtain ⟨y, hy⟩ := exists_pow_mul_eq_aux hN W.2 f hf n a p hpm hpoly
  refine ⟨y, ?_⟩
  have hzero : (τ.app W.1).hom f ^ n * (b - (τ.app W.1).hom y) = 0 := by
    rw [mul_sub, hna, ← map_pow, ← map_mul, hy, sub_self]
  have := eq_zero_of_pow_mul_eq_zero_aux τ hXd W.2 f hf _ n hzero
  exact (sub_eq_zero.mp this).symm

end Desingularization.FunctorialResolution.RelativeNormalization
