import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.AdaptedJetConditions
universe u

open Polynomial TensorProduct

namespace Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.PieceRelativeDimension

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidSmoothness.Rees

section

variable {K : Type u} [CommRing K]

lemma algebraMap_away_idempotent {e : K} (he : IsIdempotentElem e) : algebraMap K (Localization.Away e) e = 1 := by
  have hu : IsUnit (algebraMap K (Localization.Away e) e) := IsLocalization.Away.algebraMap_isUnit e
  have hid : algebraMap K (Localization.Away e) e * algebraMap K (Localization.Away e) e =
      algebraMap K (Localization.Away e) e * 1 := by
    rw [← map_mul, he.eq, mul_one]
  exact hu.mul_left_cancel hid

lemma mul_eq_zero_of_algebraMap_away_eq_zero {e : K} (he : IsIdempotentElem e) {y : K} (h : algebraMap K (Localization.Away e) y = 0) :
    e * y = 0 := by
  obtain ⟨⟨_, n, rfl⟩, hn⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers e) _ y).mp h
  rcases n with _ | n
  · simp only [pow_zero, one_mul] at hn
    rw [hn, mul_zero]
  · have : e ^ (n + 1) = e := he.pow_succ_eq n
    simpa [this] using hn

variable {A : Type u} [CommRing A] [Algebra A K]

noncomputable def restrictToIdempotent (Q : BigradedData A K) (e : K) : BigradedData A (Localization.Away e) where
  piece ν := (Q.piece ν).map (IsScalarTower.toAlgHom A K (Localization.Away e)).toLinearMap
  one_mem_piece := ⟨1, Q.one_mem_piece, by simp⟩
  mul_mem_piece ν ν' x y hx hy := by
    obtain ⟨x', hx', rfl⟩ := hx
    obtain ⟨y', hy', rfl⟩ := hy
    exact ⟨x' * y', Q.mul_mem_piece ν ν' x' y' hx' hy', by simp⟩
  piece_step n n' := Submodule.map_mono (Q.piece_step n n')
  baseIdeal := Q.baseIdeal

lemma restrictToIdempotent_piece (Q : BigradedData A K) (e : K) (ν : ℕ × ℕ) :
    ((restrictToIdempotent Q e).piece ν : Set (Localization.Away e)) = algebraMap K (Localization.Away e) '' (Q.piece ν : Set K) := by
  simp [restrictToIdempotent, Submodule.map_coe]

lemma restrictToIdempotent_isRestriction (Q : BigradedData A K) (e : K) : IsRestriction Q e (restrictToIdempotent Q e) :=
  ⟨rfl, restrictToIdempotent_piece Q e⟩

end

section

def IsSmoothOfRelativeDimension (D : ℕ) (R S : Type u) [CommRing R] [CommRing S] (i : Algebra R S) : Prop :=
  Algebra.Smooth R S ∧ ∀ P : PrimeSpectrum S,
    Module.finrank P.asIdeal.ResidueField (TensorProduct S P.asIdeal.ResidueField (KaehlerDifferential R S)) = D

lemma finrank_kaehler_fibre_eq_rankAtStalk {R S : Type u} [CommRing R] [CommRing S] [Algebra R S] [Algebra.Smooth R S]
    (P : PrimeSpectrum S) :
    Module.finrank P.asIdeal.ResidueField (TensorProduct S P.asIdeal.ResidueField (KaehlerDifferential R S)) =
      Module.rankAtStalk (KaehlerDifferential R S) P :=
  (Module.rankAtStalk_eq P).symm

lemma finrank_kaehler_fibre_of_etale {R S T : Type u} [CommRing R] [CommRing S] [CommRing T] [Algebra R S] [Algebra R T]
    [Algebra S T] [IsScalarTower R S T] [Algebra.FormallyEtale S T] [Algebra.Smooth R S] [Algebra.Smooth R T]
    (P : PrimeSpectrum T) :
    Module.finrank P.asIdeal.ResidueField (TensorProduct T P.asIdeal.ResidueField (KaehlerDifferential R T)) =
    Module.finrank (P.comap (algebraMap S T)).asIdeal.ResidueField
      (TensorProduct S (P.comap (algebraMap S T)).asIdeal.ResidueField (KaehlerDifferential R S)) := by
  rw [finrank_kaehler_fibre_eq_rankAtStalk, finrank_kaehler_fibre_eq_rankAtStalk]
  exact Module.rankAtStalk_isBaseChange (KaehlerDifferential.isBaseChange_of_formallyEtale R S T) P

lemma isSmoothOfRelativeDimension_of_etale {D : ℕ} {R S T : Type u} [CommRing R] [CommRing S] [CommRing T] (iRS : Algebra R S)
    (iRT : Algebra R T) [Algebra S T] [Algebra.Etale S T]
    (ht : ∀ r, algebraMap R T r = algebraMap S T (algebraMap R S r)) (h : IsSmoothOfRelativeDimension D R S iRS) :
    IsSmoothOfRelativeDimension D R T iRT := by
  haveI : IsScalarTower R S T := IsScalarTower.of_algebraMap_eq ht
  obtain ⟨hs, hr⟩ := h
  haveI : Algebra.Smooth R T := Algebra.Smooth.comp R S T
  refine ⟨this, fun P => ?_⟩
  rw [finrank_kaehler_fibre_of_etale (S := S) P]
  exact hr _

lemma isSmoothOfRelativeDimension_of_ringEquiv {D : ℕ} {R S S' : Type u} [CommRing R] [CommRing S] [CommRing S'] (i : Algebra R S)
    (i' : Algebra R S') (σ : S ≃+* S') (hσ : ∀ r, σ (algebraMap R S r) = algebraMap R S' r)
    (h : IsSmoothOfRelativeDimension D R S i) : IsSmoothOfRelativeDimension D R S' i' := by
  letI : Algebra S S' := σ.toRingHom.toAlgebra
  haveI : Algebra.Etale S S' :=
    Algebra.Etale.of_equiv (R := S) (A := S) (AlgEquiv.ofRingEquiv (f := σ) (fun _ => rfl))
  exact isSmoothOfRelativeDimension_of_etale i i' (fun r => (hσ r).symm) h

noncomputable abbrev polynomialAlgebraOf {k S : Type u} [Field k] [CommRing S] (ι : k →+* S) (t : S) : Algebra k[X] S :=
  (Polynomial.eval₂RingHom ι t).toAlgebra

lemma isSmoothOfRelativeDimension_polynomial_of_ringEquiv {D : ℕ} {k S S' : Type u} [Field k] [CommRing S] [CommRing S'] (ι : k →+* S) (t : S)
    (ι' : k →+* S') (t' : S') (σ : S ≃+* S') (hι : ∀ c, σ (ι c) = ι' c) (ht : σ t = t')
    (h : IsSmoothOfRelativeDimension D k[X] S (polynomialAlgebraOf ι t)) : IsSmoothOfRelativeDimension D k[X] S' (polynomialAlgebraOf ι' t') := by
  refine isSmoothOfRelativeDimension_of_ringEquiv _ _ σ (fun p => ?_) h
  show (σ : S →+* S') (p.eval₂ ι t) = p.eval₂ ι' t'
  rw [Polynomial.hom_eval₂, RingEquiv.coe_toRingHom, ht]
  congr 1
  exact RingHom.ext hι

end

section

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K]

lemma homogeneous_congr (Q : BigradedData A K) {ν : ℕ × ℕ} {x y : K} (hx : x ∈ Q.piece ν) (hy : y ∈ Q.piece ν) (h : x = y) :
    Q.generator hx = Q.generator hy := by
  subst h; rfl

lemma homogeneous_mul (Q : BigradedData A K) {ν ν' μ : ℕ × ℕ} {x y : K} (hx : x ∈ Q.piece ν) (hy : y ∈ Q.piece ν')
    (hxy : x * y ∈ Q.piece μ) (hμ : ν + ν' = μ) : Q.generator hxy = Q.generator hx * Q.generator hy := by
  subst hμ
  apply Subtype.ext
  simp [BigradedData.generator, bigradedMonomial, AddMonoidAlgebra.single_mul_single]

lemma mul_mem_of_mem_degree_zero (Q : BigradedData A K) {ν : ℕ × ℕ} {x e : K} (hx : x ∈ Q.piece ν) (he : e ∈ Q.piece 0) : x * e ∈ Q.piece ν := by
  simpa using Q.mul_mem_piece ν 0 x e hx he

noncomputable def chartDenominator (Q : BigradedData A K) {n n' : ℕ} {m₁ m₂ : K} (h₁ : m₁ ∈ Q.piece (n + 1, 0))
    (h₂ : m₂ ∈ Q.piece (0, n' + 1)) : Q.bigradedAlgebra :=
  Q.generator h₁ * Q.generator h₂ * (Q.generator (Q.piece_step 0 n' h₂) * Q.generator h₁)

lemma algebraMap_away_eq (Q : BigradedData A K) {n n' : ℕ} {m₁ m₂ : K} (h₁ : m₁ ∈ Q.piece (n + 1, 0))
    (h₂ : m₂ ∈ Q.piece (0, n' + 1)) (x : Q.bigradedAlgebra) :
    algebraMap Q.bigradedAlgebra (Localization.Away (Q.chartParameter h₁ h₂)) x =
      algebraMap (Q.Chart h₁ h₂) (Localization.Away (Q.chartParameter h₁ h₂)) (algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) x) := rfl

lemma isScalarTower_rees_chart_away (Q : BigradedData A K) {n n' : ℕ} {m₁ m₂ : K} (h₁ : m₁ ∈ Q.piece (n + 1, 0))
    (h₂ : m₂ ∈ Q.piece (0, n' + 1)) :
    @IsScalarTower Q.bigradedAlgebra (Q.Chart h₁ h₂) (Localization.Away (Q.chartParameter h₁ h₂)) Algebra.toSMul Algebra.toSMul
      Algebra.toSMul :=
  IsScalarTower.of_algebraMap_eq (fun _ => rfl)

theorem isLocalization_away_chartDenominator (Q : BigradedData A K) {n n' : ℕ} {m₁ m₂ : K} (h₁ : m₁ ∈ Q.piece (n + 1, 0))
    (h₂ : m₂ ∈ Q.piece (0, n' + 1)) :
    IsLocalization.Away (chartDenominator Q h₁ h₂) (Localization.Away (Q.chartParameter h₁ h₂)) := by
  have hu : IsUnit (IsLocalization.Away.invSelf (S := Q.Chart h₁ h₂) (Q.generator h₁ * Q.generator h₂)) :=
    IsUnit.of_mul_eq_one_right _ (IsLocalization.Away.mul_invSelf (S := Q.Chart h₁ h₂) (Q.generator h₁ * Q.generator h₂))
  have hT : Associated (Q.chartParameter h₁ h₂)
      (algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (Q.generator (Q.piece_step 0 n' h₂) * Q.generator h₁)) :=
    (associated_mul_unit_right _ _ hu).symm
  haveI : IsLocalization.Away (algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (Q.generator (Q.piece_step 0 n' h₂) * Q.generator h₁))
      (Localization.Away (Q.chartParameter h₁ h₂)) := IsLocalization.Away.of_associated hT
  haveI := isScalarTower_rees_chart_away Q h₁ h₂
  exact IsLocalization.Away.mul' (Q.Chart h₁ h₂) _ _ _

noncomputable abbrev coordinateAway (Q : BigradedData A K) {n n' : ℕ} {m₁ m₂ : K} (h₁ : m₁ ∈ Q.piece (n + 1, 0))
    (h₂ : m₂ ∈ Q.piece (0, n' + 1)) : Localization.Away (Q.chartParameter h₁ h₂) :=
  algebraMap (Q.Chart h₁ h₂) _ (Q.chartParameter h₁ h₂)

lemma coordinateAway_mul (Q : BigradedData A K) {n n' : ℕ} {m₁ m₂ : K} (h₁ : m₁ ∈ Q.piece (n + 1, 0))
    (h₂ : m₂ ∈ Q.piece (0, n' + 1)) :
    coordinateAway Q h₁ h₂ * algebraMap Q.bigradedAlgebra (Localization.Away (Q.chartParameter h₁ h₂)) (Q.generator h₁ * Q.generator h₂) =
      algebraMap Q.bigradedAlgebra (Localization.Away (Q.chartParameter h₁ h₂)) (Q.generator (Q.piece_step 0 n' h₂) * Q.generator h₁) := by
  rw [algebraMap_away_eq, algebraMap_away_eq, ← map_mul]
  congr 1
  rw [BigradedData.chartParameter, mul_assoc, mul_comm (IsLocalization.Away.invSelf _) _, IsLocalization.Away.mul_invSelf,
    mul_one]

lemma isUnit_chartDenominator_away (Q : BigradedData A K) {n n' : ℕ} {m₁ m₂ : K} (h₁ : m₁ ∈ Q.piece (n + 1, 0))
    (h₂ : m₂ ∈ Q.piece (0, n' + 1)) :
    IsUnit (algebraMap Q.bigradedAlgebra (Localization.Away (Q.chartParameter h₁ h₂)) (Q.generator h₁ * Q.generator h₂)) := by
  rw [algebraMap_away_eq]
  exact (IsLocalization.Away.algebraMap_isUnit (S := Q.Chart h₁ h₂) (Q.generator h₁ * Q.generator h₂)).map _

noncomputable abbrev fieldMapAway (k : Type u) [Field k] [Algebra k A] (Q : BigradedData A K) {n n' : ℕ} {m₁ m₂ : K}
    (h₁ : m₁ ∈ Q.piece (n + 1, 0)) (h₂ : m₂ ∈ Q.piece (0, n' + 1)) : k →+* Localization.Away (Q.chartParameter h₁ h₂) :=
  (algebraMap (Q.Chart h₁ h₂) _).comp ((algebraMap A (Q.Chart h₁ h₂)).comp (algebraMap k A))

lemma fieldMapAway_apply (k : Type u) [Field k] [Algebra k A] (Q : BigradedData A K) {n n' : ℕ} {m₁ m₂ : K}
    (h₁ : m₁ ∈ Q.piece (n + 1, 0)) (h₂ : m₂ ∈ Q.piece (0, n' + 1)) (c : k) :
    fieldMapAway k Q h₁ h₂ c = algebraMap Q.bigradedAlgebra _ (algebraMap A Q.bigradedAlgebra (algebraMap k A c)) := by
  simp only [fieldMapAway, RingHom.comp_apply]
  rw [IsScalarTower.algebraMap_apply A Q.bigradedAlgebra (Q.Chart h₁ h₂),
    ← algebraMap_away_eq]

lemma relativeDimension_iff (k : Type u) [Field k] [Algebra k A] (Q : BigradedData A K) (D : ℕ) :
    HasRelativeDimension k Q D ↔ ∀ (n n' : ℕ) (m₁ m₂ : K) (h₁ : m₁ ∈ Q.piece (n + 1, 0)) (h₂ : m₂ ∈ Q.piece (0, n' + 1)),
      IsSmoothOfRelativeDimension D k[X] (Localization.Away (Q.chartParameter h₁ h₂)) (polynomialAlgebraOf (fieldMapAway k Q h₁ h₂) (coordinateAway Q h₁ h₂)) := by
  refine forall_congr' fun n => forall_congr' fun n' => forall_congr' fun m₁ => forall_congr' fun m₂ =>
    forall_congr' fun h₁ => forall_congr' fun h₂ => ?_
  letI : Algebra k (Q.Chart h₁ h₂) := ((algebraMap A (Q.Chart h₁ h₂)).comp (algebraMap k A)).toAlgebra
  letI := Desingularization.FunctorialResolution.FormalTubes.polynomialAlgebraOf (k := k) (Q.chartParameter h₁ h₂)
  have key : ∀ p : k[X], algebraMap k[X] (Localization.Away (Q.chartParameter h₁ h₂)) p =
      Polynomial.eval₂ (fieldMapAway k Q h₁ h₂) (coordinateAway Q h₁ h₂) p := by
    intro p
    show algebraMap (Q.Chart h₁ h₂) _ (Polynomial.eval₂ (algebraMap k (Q.Chart h₁ h₂)) (Q.chartParameter h₁ h₂) p) = _
    exact Polynomial.hom_eval₂ p _ _ _
  constructor
  · intro h
    exact isSmoothOfRelativeDimension_of_ringEquiv inferInstance _ (RingEquiv.refl _) key h
  · intro h
    exact isSmoothOfRelativeDimension_of_ringEquiv (polynomialAlgebraOf (fieldMapAway k Q h₁ h₂) (coordinateAway Q h₁ h₂)) inferInstance (RingEquiv.refl _) (fun p => (key p).symm) h

end

section

lemma mul_eq_of_mul_eq_of_isUnit {R : Type u} [CommRing R] {t α β α' β' : R} (hβ : IsUnit β) (ht : t * β = α)
    (h : α * β' = α' * β) : t * β' = α' := by
  apply hβ.mul_left_cancel
  calc β * (t * β') = (t * β) * β' := by ring
    _ = α * β' := by rw [ht]
    _ = α' * β := h
    _ = β * α' := by ring

lemma isSmoothOfRelativeDimension_transfer {D : ℕ} {k R S S' : Type u} [Field k] [CommRing R] [CommRing S] [CommRing S']
    [Algebra R S] [Algebra R S'] (a : R) [IsLocalization.Away a S] [IsLocalization.Away a S']
    (ι₀ : k →+* R) (ι : k →+* S) (ι' : k →+* S') (hι : ∀ c, ι c = algebraMap R S (ι₀ c))
    (hι' : ∀ c, ι' c = algebraMap R S' (ι₀ c)) (t : S) (t' : S') (α β α' β' : R)
    (ht : t * algebraMap R S β = algebraMap R S α) (ht' : t' * algebraMap R S' β' = algebraMap R S' α')
    (hβ : IsUnit (algebraMap R S β)) (hβ' : IsUnit (algebraMap R S' β')) (hαβ : α * β' = α' * β)
    (h : IsSmoothOfRelativeDimension D k[X] S (polynomialAlgebraOf ι t)) : IsSmoothOfRelativeDimension D k[X] S' (polynomialAlgebraOf ι' t') := by
  let σ : S ≃ₐ[R] S' := IsLocalization.algEquiv (Submonoid.powers a) S S'
  refine isSmoothOfRelativeDimension_polynomial_of_ringEquiv ι t ι' t' σ.toRingEquiv (fun c => ?_) ?_ h
  · show σ (ι c) = ι' c
    rw [hι, hι', σ.commutes]
  · show σ t = t'
    have h1 : σ t * algebraMap R S' β = algebraMap R S' α := by
      rw [← σ.commutes, ← σ.commutes, ← map_mul, ht]
    have hu : IsUnit (algebraMap R S' β) := by
      rw [← σ.commutes]; exact hβ.map σ
    have h2 : σ t * algebraMap R S' β' = algebraMap R S' α' :=
      mul_eq_of_mul_eq_of_isUnit hu h1 (by rw [← map_mul, ← map_mul, hαβ])
    exact hβ'.mul_right_cancel (h2.trans ht'.symm)

lemma isLocalization_away_of_surjective {R R' S : Type u} [CommRing R] [CommRing R'] [CommRing S] [Algebra R' S] [Algebra R S]
    (π : R →+* R') (hπ : Function.Surjective π) (hS : ∀ r, algebraMap R S r = algebraMap R' S (π r))
    (a : R) [IsLocalization.Away (π a) S] (hker : ∀ r, π r = 0 → a * r = 0) :
    IsLocalization.Away a S := by
  refine IsLocalization.Away.mk a ?_ (fun z => ?_) (fun x y h => ?_)
  · rw [hS]; exact IsLocalization.Away.algebraMap_isUnit (π a)
  · obtain ⟨n, b', hb⟩ := IsLocalization.Away.surj (π a) z
    obtain ⟨b, rfl⟩ := hπ b'
    exact ⟨n, b, by rw [hS, hS]; exact hb⟩
  · rw [hS, hS] at h
    obtain ⟨n, hn⟩ := IsLocalization.Away.exists_of_eq (π a) h
    refine ⟨n + 1, ?_⟩
    have : π (a ^ n * (x - y)) = 0 := by rw [map_mul, map_sub, map_pow, mul_sub, hn, sub_self]
    have h2 := hker _ this
    linear_combination h2

end

section

variable {A K A' L : Type u} [CommRing A] [CommRing K] [Algebra A K] [CommRing A'] [CommRing L] [Algebra A' L]

lemma mapRingHom_mem_rees (Q : BigradedData A K) (Q' : BigradedData A' L) (α : A →+* A') (ρ : K →+* L)
    (hα : ∀ a, ρ (algebraMap A K a) = algebraMap A' L (α a))
    (hM : ∀ ν x, x ∈ Q.piece ν → ρ x ∈ Q'.piece ν) (s : Q.bigradedAlgebra) :
    AddMonoidAlgebra.mapRingHom (ℕ × ℕ) ρ (s : AddMonoidAlgebra K (ℕ × ℕ)) ∈ Q'.bigradedAlgebra := by
  obtain ⟨s, hs⟩ := s
  induction hs using Algebra.adjoin_induction with
  | mem f hf =>
    obtain ⟨ν, x, hx, rfl⟩ := hf
    simp only [bigradedMonomial, AddMonoidAlgebra.mapRingHom_single]
    exact Q'.bigradedMonomial_mem (hM ν x hx)
  | algebraMap a =>
    show AddMonoidAlgebra.mapRingHom (ℕ × ℕ) ρ (algebraMap A (AddMonoidAlgebra K (ℕ × ℕ)) a) ∈ Q'.bigradedAlgebra
    rw [AddMonoidAlgebra.coe_algebraMap, Function.comp_apply, AddMonoidAlgebra.mapRingHom_single, hα]
    exact Q'.bigradedAlgebra.algebraMap_mem (α a)
  | add f g _ _ hf hg => rw [map_add]; exact add_mem hf hg
  | mul f g _ _ hf hg => rw [map_mul]; exact mul_mem hf hg

noncomputable def reesMap (Q : BigradedData A K) (Q' : BigradedData A' L) (α : A →+* A') (ρ : K →+* L)
    (hα : ∀ a, ρ (algebraMap A K a) = algebraMap A' L (α a))
    (hM : ∀ ν x, x ∈ Q.piece ν → ρ x ∈ Q'.piece ν) : Q.bigradedAlgebra →+* Q'.bigradedAlgebra :=
  ((AddMonoidAlgebra.mapRingHom (ℕ × ℕ) ρ).comp (Q.bigradedAlgebra.val : Q.bigradedAlgebra →ₐ[A] _).toRingHom).codRestrict Q'.bigradedAlgebra
    (mapRingHom_mem_rees Q Q' α ρ hα hM)

variable {Q : BigradedData A K} {Q' : BigradedData A' L} {α : A →+* A'} {ρ : K →+* L}
  {hα : ∀ a, ρ (algebraMap A K a) = algebraMap A' L (α a)} {hM : ∀ ν x, x ∈ Q.piece ν → ρ x ∈ Q'.piece ν}

lemma coe_reesMap (s : Q.bigradedAlgebra) :
    (reesMap Q Q' α ρ hα hM s : AddMonoidAlgebra L (ℕ × ℕ)) = AddMonoidAlgebra.mapRingHom (ℕ × ℕ) ρ s := rfl

lemma reesMap_homogeneous {ν : ℕ × ℕ} {x : K} (hx : x ∈ Q.piece ν) (hx' : ρ x ∈ Q'.piece ν) :
    reesMap Q Q' α ρ hα hM (Q.generator hx) = Q'.generator hx' := by
  apply Subtype.ext
  rw [coe_reesMap]
  simp [BigradedData.generator, bigradedMonomial]

lemma reesMap_algebraMap (a : A) : reesMap Q Q' α ρ hα hM (algebraMap A Q.bigradedAlgebra a) = algebraMap A' Q'.bigradedAlgebra (α a) := by
  apply Subtype.ext
  rw [coe_reesMap]
  show AddMonoidAlgebra.mapRingHom (ℕ × ℕ) ρ (algebraMap A (AddMonoidAlgebra K (ℕ × ℕ)) a) =
    algebraMap A' (AddMonoidAlgebra L (ℕ × ℕ)) (α a)
  rw [AddMonoidAlgebra.coe_algebraMap, AddMonoidAlgebra.coe_algebraMap, Function.comp_apply, Function.comp_apply,
    AddMonoidAlgebra.mapRingHom_single, hα]

end

section

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K]

lemma restrict_mem {Q : BigradedData A K} {e : K} {Qe : BigradedData A (Localization.Away e)} (hR : IsRestriction Q e Qe) :
    ∀ ν x, x ∈ Q.piece ν → algebraMap K (Localization.Away e) x ∈ Qe.piece ν := by
  intro ν x hx
  have : algebraMap K (Localization.Away e) x ∈ (Qe.piece ν : Set _) := by rw [hR.2 ν]; exact ⟨x, hx, rfl⟩
  exact this

noncomputable abbrev restrictReesHom (Q : BigradedData A K) (e : K) (Qe : BigradedData A (Localization.Away e))
    (hR : IsRestriction Q e Qe) : Q.bigradedAlgebra →+* Qe.bigradedAlgebra :=
  reesMap Q Qe (RingHom.id A) (algebraMap K (Localization.Away e))
    (fun a => (IsScalarTower.algebraMap_apply A K (Localization.Away e) a).symm) (restrict_mem hR)

variable {Q : BigradedData A K} {e : K} {Qe : BigradedData A (Localization.Away e)}

lemma restrictReesHom_surjective (hR : IsRestriction Q e Qe) : Function.Surjective (restrictReesHom Q e Qe hR) := by
  rintro ⟨F, hF⟩
  suffices ∃ s : Q.bigradedAlgebra, (restrictReesHom Q e Qe hR s : AddMonoidAlgebra _ (ℕ × ℕ)) = F by
    obtain ⟨s, hs⟩ := this
    exact ⟨s, Subtype.ext hs⟩
  induction hF using Algebra.adjoin_induction with
  | mem f hf =>
    obtain ⟨ν, y, hy, rfl⟩ := hf
    have : y ∈ (Qe.piece ν : Set _) := hy
    rw [hR.2 ν] at this
    obtain ⟨x, hx, rfl⟩ := this
    exact ⟨Q.generator hx, by rw [reesMap_homogeneous hx hy]; rfl⟩
  | algebraMap a => exact ⟨algebraMap A Q.bigradedAlgebra a, by rw [reesMap_algebraMap]; rfl⟩
  | add f g _ _ hf hg =>
    obtain ⟨s, hs⟩ := hf
    obtain ⟨t, ht⟩ := hg
    exact ⟨s + t, by rw [map_add, AddMemClass.coe_add, hs, ht]⟩
  | mul f g _ _ hf hg =>
    obtain ⟨s, hs⟩ := hf
    obtain ⟨t, ht⟩ := hg
    exact ⟨s * t, by rw [map_mul, MulMemClass.coe_mul, hs, ht]⟩

lemma mul_eq_zero_of_restrictReesHom_eq_zero (he0 : e ∈ Q.piece 0) (he : IsIdempotentElem e) (hR : IsRestriction Q e Qe) (s : Q.bigradedAlgebra)
    (hs : restrictReesHom Q e Qe hR s = 0) : Q.generator he0 * s = 0 := by
  apply Subtype.ext
  have h0 : AddMonoidAlgebra.mapRingHom (ℕ × ℕ) (algebraMap K (Localization.Away e))
      (s : AddMonoidAlgebra K (ℕ × ℕ)) = 0 := congrArg Subtype.val hs
  rw [MulMemClass.coe_mul, ZeroMemClass.coe_zero]
  ext ν
  have := congrArg (fun F => AddMonoidAlgebra.coeff F ν) h0
  simp only [AddMonoidAlgebra.coeff_mapRingHom, AddMonoidAlgebra.coeff_zero] at this
  show AddMonoidAlgebra.coeff (AddMonoidAlgebra.single 0 e * (s : AddMonoidAlgebra K (ℕ × ℕ))) ν = _
  rw [AddMonoidAlgebra.coeff_single_zero_mul, AddMonoidAlgebra.coeff_zero]
  exact mul_eq_zero_of_algebraMap_away_eq_zero he this

lemma restrictReesHom_homogeneous (he : IsIdempotentElem e) (hR : IsRestriction Q e Qe) {ν : ℕ × ℕ} {x : K}
    (hxe : x * e ∈ Q.piece ν) (hy : algebraMap K (Localization.Away e) x ∈ Qe.piece ν) :
    restrictReesHom Q e Qe hR (Q.generator hxe) = Qe.generator hy := by
  rw [reesMap_homogeneous hxe (restrict_mem hR _ _ hxe)]
  exact homogeneous_congr _ _ _ (by rw [map_mul, algebraMap_away_idempotent he, mul_one])

end

section

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K]

noncomputable abbrev restrictAlgebra (Q : BigradedData A K) (e : K) (Qe : BigradedData A (Localization.Away e))
    (hR : IsRestriction Q e Qe) {n n' : ℕ} {y₁ y₂ : Localization.Away e} (hy₁ : y₁ ∈ Qe.piece (n + 1, 0))
    (hy₂ : y₂ ∈ Qe.piece (0, n' + 1)) : Algebra Q.bigradedAlgebra (Localization.Away (Qe.chartParameter hy₁ hy₂)) :=
  ((algebraMap Qe.bigradedAlgebra (Localization.Away (Qe.chartParameter hy₁ hy₂))).comp (restrictReesHom Q e Qe hR)).toAlgebra

lemma restrict_isLocalization_away (Q : BigradedData A K) {e : K} (he0 : e ∈ Q.piece 0) (he : IsIdempotentElem e)
    (Qe : BigradedData A (Localization.Away e)) (hR : IsRestriction Q e Qe)
    {n n' : ℕ} {x₁ x₂ : K} (hx₁ : x₁ ∈ Q.piece (n + 1, 0)) (hx₂ : x₂ ∈ Q.piece (0, n' + 1))
    (hy₁ : algebraMap K _ x₁ ∈ Qe.piece (n + 1, 0)) (hy₂ : algebraMap K _ x₂ ∈ Qe.piece (0, n' + 1)) :
    @IsLocalization.Away Q.bigradedAlgebra _ (chartDenominator Q (mul_mem_of_mem_degree_zero Q hx₁ he0) (mul_mem_of_mem_degree_zero Q hx₂ he0))
      (Localization.Away (Qe.chartParameter hy₁ hy₂)) _ (restrictAlgebra Q e Qe hR hy₁ hy₂) := by
  letI := restrictAlgebra Q e Qe hR hy₁ hy₂
  haveI := isLocalization_away_chartDenominator Qe hy₁ hy₂
  have hw : restrictReesHom Q e Qe hR (chartDenominator Q (mul_mem_of_mem_degree_zero Q hx₁ he0) (mul_mem_of_mem_degree_zero Q hx₂ he0)) = chartDenominator Qe hy₁ hy₂ := by
    simp only [chartDenominator, map_mul]
    rw [restrictReesHom_homogeneous he hR (mul_mem_of_mem_degree_zero Q hx₁ he0) hy₁, restrictReesHom_homogeneous he hR (mul_mem_of_mem_degree_zero Q hx₂ he0) hy₂,
      restrictReesHom_homogeneous he hR (Q.piece_step 0 n' (mul_mem_of_mem_degree_zero Q hx₂ he0)) (Qe.piece_step 0 n' hy₂)]
  haveI : IsLocalization.Away (restrictReesHom Q e Qe hR (chartDenominator Q (mul_mem_of_mem_degree_zero Q hx₁ he0) (mul_mem_of_mem_degree_zero Q hx₂ he0)))
      (Localization.Away (Qe.chartParameter hy₁ hy₂)) := by rw [hw]; infer_instance
  refine isLocalization_away_of_surjective (restrictReesHom Q e Qe hR) (restrictReesHom_surjective hR) (fun r => rfl) _ (fun r hr => ?_)
  have h0 := mul_eq_zero_of_restrictReesHom_eq_zero he0 he hR r hr
  have hsplit : Q.generator (mul_mem_of_mem_degree_zero Q hx₁ he0) = Q.generator hx₁ * Q.generator he0 := homogeneous_mul Q hx₁ he0 _ (add_zero _)
  have hw' : chartDenominator Q (mul_mem_of_mem_degree_zero Q hx₁ he0) (mul_mem_of_mem_degree_zero Q hx₂ he0) = (Q.generator hx₁ * Q.generator (mul_mem_of_mem_degree_zero Q hx₂ he0) *
      (Q.generator (Q.piece_step 0 n' (mul_mem_of_mem_degree_zero Q hx₂ he0)) * Q.generator (mul_mem_of_mem_degree_zero Q hx₁ he0))) * Q.generator he0 := by
    rw [chartDenominator]; nth_rewrite 1 [hsplit]; ring
  rw [hw', mul_assoc, h0, mul_zero]

lemma isSmoothOfRelativeDimension_restrict (k : Type u) [Field k] [Algebra k A] {D : ℕ} (Q : BigradedData A K) {e : K} (he0 : e ∈ Q.piece 0)
    (he : IsIdempotentElem e) (Qe : BigradedData A (Localization.Away e)) (hR : IsRestriction Q e Qe)
    {n n' : ℕ} {x₁ x₂ : K} (hx₁ : x₁ ∈ Q.piece (n + 1, 0)) (hx₂ : x₂ ∈ Q.piece (0, n' + 1))
    (hy₁ : algebraMap K _ x₁ ∈ Qe.piece (n + 1, 0)) (hy₂ : algebraMap K _ x₂ ∈ Qe.piece (0, n' + 1)) :
    IsSmoothOfRelativeDimension D k[X] (Localization.Away (Q.chartParameter (mul_mem_of_mem_degree_zero Q hx₁ he0) (mul_mem_of_mem_degree_zero Q hx₂ he0)))
        (polynomialAlgebraOf (fieldMapAway k Q (mul_mem_of_mem_degree_zero Q hx₁ he0) (mul_mem_of_mem_degree_zero Q hx₂ he0)) (coordinateAway Q (mul_mem_of_mem_degree_zero Q hx₁ he0) (mul_mem_of_mem_degree_zero Q hx₂ he0))) ↔
      IsSmoothOfRelativeDimension D k[X] (Localization.Away (Qe.chartParameter hy₁ hy₂)) (polynomialAlgebraOf (fieldMapAway k Qe hy₁ hy₂) (coordinateAway Qe hy₁ hy₂)) := by
  letI := restrictAlgebra Q e Qe hR hy₁ hy₂
  haveI := restrict_isLocalization_away Q he0 he Qe hR hx₁ hx₂ hy₁ hy₂
  haveI := isLocalization_away_chartDenominator Q (mul_mem_of_mem_degree_zero Q hx₁ he0) (mul_mem_of_mem_degree_zero Q hx₂ he0)
  have hres : ∀ s : Q.bigradedAlgebra, algebraMap Q.bigradedAlgebra (Localization.Away (Qe.chartParameter hy₁ hy₂)) s =
      algebraMap Qe.bigradedAlgebra _ (restrictReesHom Q e Qe hR s) := fun s => rfl
  have hβ' : restrictReesHom Q e Qe hR (Q.generator (mul_mem_of_mem_degree_zero Q hx₁ he0) * Q.generator (mul_mem_of_mem_degree_zero Q hx₂ he0)) = Qe.generator hy₁ * Qe.generator hy₂ := by
    rw [map_mul, restrictReesHom_homogeneous he hR (mul_mem_of_mem_degree_zero Q hx₁ he0) hy₁, restrictReesHom_homogeneous he hR (mul_mem_of_mem_degree_zero Q hx₂ he0) hy₂]
  have hα' : restrictReesHom Q e Qe hR (Q.generator (Q.piece_step 0 n' (mul_mem_of_mem_degree_zero Q hx₂ he0)) * Q.generator (mul_mem_of_mem_degree_zero Q hx₁ he0)) =
      Qe.generator (Qe.piece_step 0 n' hy₂) * Qe.generator hy₁ := by
    rw [map_mul, restrictReesHom_homogeneous he hR (Q.piece_step 0 n' (mul_mem_of_mem_degree_zero Q hx₂ he0)) (Qe.piece_step 0 n' hy₂), restrictReesHom_homogeneous he hR (mul_mem_of_mem_degree_zero Q hx₁ he0) hy₁]
  have hι' : ∀ c : k, fieldMapAway k Qe hy₁ hy₂ c = algebraMap Q.bigradedAlgebra (Localization.Away (Qe.chartParameter hy₁ hy₂))
      (((algebraMap A Q.bigradedAlgebra).comp (algebraMap k A)) c) := by
    intro c
    rw [fieldMapAway_apply, RingHom.comp_apply, hres, reesMap_algebraMap, RingHom.id_apply]
  have hι : ∀ c : k, fieldMapAway k Q (mul_mem_of_mem_degree_zero Q hx₁ he0) (mul_mem_of_mem_degree_zero Q hx₂ he0) c =
      algebraMap Q.bigradedAlgebra _ (((algebraMap A Q.bigradedAlgebra).comp (algebraMap k A)) c) :=
    fun c => fieldMapAway_apply k Q _ _ c
  have ht' : coordinateAway Qe hy₁ hy₂ * algebraMap Q.bigradedAlgebra (Localization.Away (Qe.chartParameter hy₁ hy₂))
      (Q.generator (mul_mem_of_mem_degree_zero Q hx₁ he0) * Q.generator (mul_mem_of_mem_degree_zero Q hx₂ he0)) =
      algebraMap Q.bigradedAlgebra _ (Q.generator (Q.piece_step 0 n' (mul_mem_of_mem_degree_zero Q hx₂ he0)) * Q.generator (mul_mem_of_mem_degree_zero Q hx₁ he0)) := by
    rw [hres, hres, hβ', hα']; exact coordinateAway_mul Qe hy₁ hy₂
  have hu' : IsUnit (algebraMap Q.bigradedAlgebra (Localization.Away (Qe.chartParameter hy₁ hy₂))
      (Q.generator (mul_mem_of_mem_degree_zero Q hx₁ he0) * Q.generator (mul_mem_of_mem_degree_zero Q hx₂ he0))) := by
    rw [hres, hβ']; exact isUnit_chartDenominator_away Qe hy₁ hy₂
  constructor
  · intro h
    exact isSmoothOfRelativeDimension_transfer (chartDenominator Q (mul_mem_of_mem_degree_zero Q hx₁ he0) (mul_mem_of_mem_degree_zero Q hx₂ he0)) _ _ _ hι hι' _ _ _ _ _ _
      (coordinateAway_mul Q _ _) ht' (isUnit_chartDenominator_away Q _ _) hu' rfl h
  · intro h
    exact isSmoothOfRelativeDimension_transfer (chartDenominator Q (mul_mem_of_mem_degree_zero Q hx₁ he0) (mul_mem_of_mem_degree_zero Q hx₂ he0)) _ _ _ hι' hι _ _ _ _ _ _
      ht' (coordinateAway_mul Q _ _) hu' (isUnit_chartDenominator_away Q _ _) rfl h

end

section

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K]

lemma chartDenominator_mul_idempotent (Q : BigradedData A K) {e : K} (he0 : e ∈ Q.piece 0) (he : IsIdempotentElem e) {n n' : ℕ} {w₁ w₂ : K}
    (h₁ : w₁ ∈ Q.piece (n + 1, 0)) (h₂ : w₂ ∈ Q.piece (0, n' + 1)) (hw : w₁ * e = w₁) :
    chartDenominator Q (mul_mem_of_mem_degree_zero Q h₁ he0) (mul_mem_of_mem_degree_zero Q h₂ he0) = chartDenominator Q h₁ h₂ := by
  apply Subtype.ext
  simp only [chartDenominator, BigradedData.generator, bigradedMonomial, MulMemClass.coe_mul, AddMonoidAlgebra.single_mul_single]
  congr 1
  have hee : e * e = e := he.eq
  calc w₁ * e * (w₂ * e) * (w₂ * e * (w₁ * e)) = (w₁ * e) * (w₁ * e) * w₂ * w₂ * (e * e) := by ring
    _ = w₁ * w₁ * w₂ * w₂ * e := by rw [hw, hee]
    _ = (w₁ * e) * w₁ * w₂ * w₂ := by ring
    _ = w₁ * w₂ * (w₂ * w₁) := by rw [hw]; ring

theorem piece_relativeDimension : Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.PiecewiseRelativeDimension.{u} := by
  intro k _ _ A K _ _ _ _ _ _ _ Q D e he0 he hQe n n' w₁ w₂ h₁ h₂ hw
  have hR := restrictToIdempotent_isRestriction Q e
  have hy₁ := restrict_mem hR _ _ h₁
  have hy₂ := restrict_mem hR _ _ h₂
  have hG := (relativeDimension_iff k (restrictToIdempotent Q e) D).1 (hQe _ hR) n n' _ _ hy₁ hy₂
  have hG' := (isSmoothOfRelativeDimension_restrict k Q he0 he (restrictToIdempotent Q e) hR h₁ h₂ hy₁ hy₂).2 hG
  have hG2 : IsSmoothOfRelativeDimension D k[X] (Localization.Away (Q.chartParameter h₁ h₂)) (polynomialAlgebraOf (fieldMapAway k Q h₁ h₂) (coordinateAway Q h₁ h₂)) := by
    haveI i1 := isLocalization_away_chartDenominator Q (mul_mem_of_mem_degree_zero Q h₁ he0) (mul_mem_of_mem_degree_zero Q h₂ he0)
    rw [chartDenominator_mul_idempotent Q he0 he h₁ h₂ hw] at i1
    haveI i2 := isLocalization_away_chartDenominator Q h₁ h₂
    have hαβ : (Q.generator (Q.piece_step 0 n' (mul_mem_of_mem_degree_zero Q h₂ he0)) * Q.generator (mul_mem_of_mem_degree_zero Q h₁ he0)) * (Q.generator h₁ * Q.generator h₂) =
        (Q.generator (Q.piece_step 0 n' h₂) * Q.generator h₁) * (Q.generator (mul_mem_of_mem_degree_zero Q h₁ he0) * Q.generator (mul_mem_of_mem_degree_zero Q h₂ he0)) := by
      apply Subtype.ext
      simp only [BigradedData.generator, bigradedMonomial, MulMemClass.coe_mul, AddMonoidAlgebra.single_mul_single]
      congr 1
      ring
    exact isSmoothOfRelativeDimension_transfer (k := k) (R := Q.bigradedAlgebra) (S := Localization.Away (Q.chartParameter (mul_mem_of_mem_degree_zero Q h₁ he0) (mul_mem_of_mem_degree_zero Q h₂ he0)))
      (S' := Localization.Away (Q.chartParameter h₁ h₂)) (chartDenominator Q h₁ h₂) ((algebraMap A Q.bigradedAlgebra).comp (algebraMap k A))
      (fieldMapAway k Q (mul_mem_of_mem_degree_zero Q h₁ he0) (mul_mem_of_mem_degree_zero Q h₂ he0)) (fieldMapAway k Q h₁ h₂)
      (fun c => fieldMapAway_apply k Q (mul_mem_of_mem_degree_zero Q h₁ he0) (mul_mem_of_mem_degree_zero Q h₂ he0) c) (fun c => fieldMapAway_apply k Q h₁ h₂ c)
      (coordinateAway Q (mul_mem_of_mem_degree_zero Q h₁ he0) (mul_mem_of_mem_degree_zero Q h₂ he0)) (coordinateAway Q h₁ h₂)
      (Q.generator (Q.piece_step 0 n' (mul_mem_of_mem_degree_zero Q h₂ he0)) * Q.generator (mul_mem_of_mem_degree_zero Q h₁ he0)) (Q.generator (mul_mem_of_mem_degree_zero Q h₁ he0) * Q.generator (mul_mem_of_mem_degree_zero Q h₂ he0))
      (Q.generator (Q.piece_step 0 n' h₂) * Q.generator h₁) (Q.generator h₁ * Q.generator h₂)
      (coordinateAway_mul Q (mul_mem_of_mem_degree_zero Q h₁ he0) (mul_mem_of_mem_degree_zero Q h₂ he0)) (coordinateAway_mul Q h₁ h₂)
      (isUnit_chartDenominator_away Q (mul_mem_of_mem_degree_zero Q h₁ he0) (mul_mem_of_mem_degree_zero Q h₂ he0)) (isUnit_chartDenominator_away Q h₁ h₂) hαβ hG'
  letI : Algebra k (Q.Chart h₁ h₂) := ((algebraMap A (Q.Chart h₁ h₂)).comp (algebraMap k A)).toAlgebra
  letI := Desingularization.FunctorialResolution.FormalTubes.polynomialAlgebraOf (k := k) (Q.chartParameter h₁ h₂)
  have key : ∀ p : k[X], algebraMap k[X] (Localization.Away (Q.chartParameter h₁ h₂)) p =
      Polynomial.eval₂ (fieldMapAway k Q h₁ h₂) (coordinateAway Q h₁ h₂) p := by
    intro p
    show algebraMap (Q.Chart h₁ h₂) _ (Polynomial.eval₂ (algebraMap k (Q.Chart h₁ h₂)) (Q.chartParameter h₁ h₂) p) = _
    exact Polynomial.hom_eval₂ p _ _ _
  exact isSmoothOfRelativeDimension_of_ringEquiv (polynomialAlgebraOf (fieldMapAway k Q h₁ h₂) (coordinateAway Q h₁ h₂)) inferInstance (RingEquiv.refl _) (fun p => (key p).symm) hG2

end

end Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.PieceRelativeDimension
