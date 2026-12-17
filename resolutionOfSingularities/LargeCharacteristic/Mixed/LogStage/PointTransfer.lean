import LargeCharacteristic.Stage.Localisation

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory

namespace LargeCharacteristic.Mixed

theorem pointTransfer_coe_algebraMap {R : Type*} [CommRing R] {r : ℕ}
    (S : Subalgebra R (Laurent R r)) (b : R) :
    ((algebraMap R S b : S) : Laurent R r) = AddMonoidAlgebra.single 0 b := by
  rw [Subalgebra.coe_algebraMap, AddMonoidAlgebra.coe_algebraMap]
  rfl

variable {X : Scheme.{u}}

def PointTransferCorr (st : Stage X) (U V : X.affineOpens) (q : Ideal (st.affine U).algebra)
    (q' : Ideal (st.affine V).algebra) (hq : q.IsPrime) (hq' : q'.IsPrime) : Prop :=
  degreeSet q' = degreeSet q ∧
    have := hq
    have := hq'
    ∃ φ : Localization.AtPrime q ≃+* Localization.AtPrime q', ∀ j,
      φ (algebraMap (st.affine U).algebra (Localization.AtPrime q) ((st.affine U).tauElem j)) =
        algebraMap (st.affine V).algebra (Localization.AtPrime q') ((st.affine V).tauElem j)

theorem pointTransferCorr_symm {st : Stage X} {U V : X.affineOpens}
    {q : Ideal (st.affine U).algebra} {q' : Ideal (st.affine V).algebra} {hq : q.IsPrime}
    {hq' : q'.IsPrime} (c : PointTransferCorr st U V q q' hq hq') :
    PointTransferCorr st V U q' q hq' hq := by
  have := hq
  have := hq'
  obtain ⟨hd, φ, hφ⟩ := c
  refine ⟨hd.symm, φ.symm, fun j => ?_⟩
  rw [RingEquiv.symm_apply_eq]
  exact (hφ j).symm

theorem pointTransferCorr_trans {st : Stage X} {U V W : X.affineOpens}
    {q : Ideal (st.affine U).algebra} {q' : Ideal (st.affine V).algebra}
    {q'' : Ideal (st.affine W).algebra} {hq : q.IsPrime} {hq' : q'.IsPrime} {hq'' : q''.IsPrime}
    (c1 : PointTransferCorr st U V q q' hq hq') (c2 : PointTransferCorr st V W q' q'' hq' hq'') :
    PointTransferCorr st U W q q'' hq hq'' := by
  have := hq
  have := hq'
  have := hq''
  obtain ⟨hd1, φ1, hφ1⟩ := c1
  obtain ⟨hd2, φ2, hφ2⟩ := c2
  refine ⟨hd2.trans hd1, φ1.trans φ2, fun j => ?_⟩
  rw [RingEquiv.trans_apply, hφ1, hφ2]

theorem pointTransfer_comap_primeIdealOf (V : X.affineOpens) (g : Γ(X, V)) (x : X)
    (hxV : x ∈ V.1) (hxW : x ∈ (X.affineBasicOpen g).1) :
    ((X.affineBasicOpen g).2.primeIdealOf ⟨x, hxW⟩).asIdeal.comap
      ((X.presheaf.map (homOfLE (X.basicOpen_le g)).op).hom :
        Γ(X, V) →+* Γ(X, X.affineBasicOpen g)) =
      (V.2.primeIdealOf ⟨x, hxV⟩).asIdeal := by
  have hV : IsAffineOpen V.1 := V.2
  have hW : IsAffineOpen (X.affineBasicOpen g).1 := (X.affineBasicOpen g).2
  have h := IsAffineOpen.comap_primeIdealOf_appLE (f := 𝟙 X) V.1 hV (X.affineBasicOpen g).1 hW
    (X.basicOpen_le g) hxW
  have h2 := congrArg PrimeSpectrum.asIdeal h
  simp only [Scheme.Hom.appLE] at h2
  exact h2

theorem pointTransfer_comap (st : Stage X) (V : X.affineOpens) (g : Γ(X, V))
    (φ : (st.affine V).algebra →+* (st.affine (X.affineBasicOpen g)).algebra)
    (hφ : ∀ (x : (st.affine V).algebra) (l : Fin st.r → ℤ),
      (φ x : Laurent Γ(X, X.affineBasicOpen g) st.r).coeff l =
        (X.presheaf.map (homOfLE (X.basicOpen_le g)).op).hom ((x : Laurent Γ(X, V) st.r).coeff l))
    (hloc : letI := φ.toAlgebra
      IsLocalization.Away (algebraMap Γ(X, V) (st.affine V).algebra g)
        (st.affine (X.affineBasicOpen g)).algebra)
    (q' : Ideal (st.affine (X.affineBasicOpen g)).algebra) (hq' : q'.IsPrime)
    (q : Ideal (st.affine V).algebra) (hq : q.IsPrime) (hqq : q = q'.comap φ) :
    PointTransferCorr st V (X.affineBasicOpen g) q q' hq hq' := by
  subst hqq
  let ρ : Γ(X, V) →+* Γ(X, X.affineBasicOpen g) :=
    (X.presheaf.map (homOfLE (X.basicOpen_le g)).op).hom
  obtain ⟨hdeg, -, -⟩ := degreeSet_comap_of_isLocalization (st.affine V).algebra_isGraded
    (st.affine (X.affineBasicOpen g)).algebra_isGraded ρ φ hφ g hloc q'
  refine ⟨hdeg.symm, ?_⟩
  let _ := φ.toAlgebra
  have := hloc
  have : IsLocalization.AtPrime (Localization.AtPrime q')
      (q'.comap (algebraMap (st.affine V).algebra (st.affine (X.affineBasicOpen g)).algebra)) :=
    IsLocalization.isLocalization_isLocalization_atPrime_isLocalization
      (Submonoid.powers (algebraMap Γ(X, V) (st.affine V).algebra g))
      (T := Localization.AtPrime q') q'
  let e := IsLocalization.algEquiv (q'.comap φ).primeCompl (Localization.AtPrime (q'.comap φ))
    (Localization.AtPrime q')
  have hφτ : ∀ j, φ ((st.affine V).tauElem j) = (st.affine (X.affineBasicOpen g)).tauElem j := by
    intro j
    apply Subtype.ext
    rw [← AddMonoidAlgebra.coeff_inj]
    ext m
    rw [hφ]
    simp only [AffineStage.tauElem, Laurent.tau, Laurent.monomial, AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply]
    split_ifs <;> first | rfl | exact map_zero _ | exact map_one _
  refine ⟨e.toRingEquiv, fun j => ?_⟩
  show e _ = _
  rw [AlgEquiv.commutes,
    IsScalarTower.algebraMap_apply (st.affine V).algebra (st.affine (X.affineBasicOpen g)).algebra
      (Localization.AtPrime q')]
  congr 1
  exact hφτ j

theorem pointTransfer_phi_algebraMap (st : Stage X) (V : X.affineOpens) (g : Γ(X, V))
    (φ : (st.affine V).algebra →+* (st.affine (X.affineBasicOpen g)).algebra)
    (hφ : ∀ (x : (st.affine V).algebra) (l : Fin st.r → ℤ),
      (φ x : Laurent Γ(X, X.affineBasicOpen g) st.r).coeff l =
        (X.presheaf.map (homOfLE (X.basicOpen_le g)).op).hom ((x : Laurent Γ(X, V) st.r).coeff l)) :
    φ.comp (algebraMap Γ(X, V) (st.affine V).algebra) =
      (algebraMap Γ(X, X.affineBasicOpen g) (st.affine (X.affineBasicOpen g)).algebra).comp
        ((X.presheaf.map (homOfLE (X.basicOpen_le g)).op).hom :
          Γ(X, V) →+* Γ(X, X.affineBasicOpen g)) := by
  let ρ : Γ(X, V) →+* Γ(X, X.affineBasicOpen g) :=
    (X.presheaf.map (homOfLE (X.basicOpen_le g)).op).hom
  have hφ' : ∀ (x : (st.affine V).algebra) (l : Fin st.r → ℤ),
      (φ x : Laurent Γ(X, X.affineBasicOpen g) st.r).coeff l = ρ ((x : Laurent Γ(X, V) st.r).coeff l) :=
    hφ
  refine RingHom.ext fun b => ?_
  show φ (algebraMap Γ(X, V) (st.affine V).algebra b) =
    algebraMap Γ(X, X.affineBasicOpen g) (st.affine (X.affineBasicOpen g)).algebra (ρ b)
  apply Subtype.ext
  rw [← AddMonoidAlgebra.coeff_inj]
  ext m
  rw [hφ', pointTransfer_coe_algebraMap, pointTransfer_coe_algebraMap, AddMonoidAlgebra.coeff_single,
    AddMonoidAlgebra.coeff_single, Finsupp.single_apply, Finsupp.single_apply]
  split_ifs <;> first | rfl | exact map_zero _

theorem pointTransfer_of_basicOpen (st : Stage X)
    (V : X.affineOpens) (g : Γ(X, V)) (W : X.affineOpens) (hW : W = X.affineBasicOpen g) (x : X)
    (hxV : x ∈ V.1) (hxW : x ∈ W.1) (q' : Ideal (st.affine W).algebra)
    (hq' : (st.affine W).IsPoint q')
    (hqx : q'.comap (algebraMap Γ(X, W) (st.affine W).algebra) =
      (W.2.primeIdealOf ⟨x, hxW⟩).asIdeal) :
    ∃ (q : Ideal (st.affine V).algebra) (hq : (st.affine V).IsPoint q),
      q.comap (algebraMap Γ(X, V) (st.affine V).algebra) = (V.2.primeIdealOf ⟨x, hxV⟩).asIdeal ∧
      PointTransferCorr st V W q q' hq.1 hq'.1 := by
  subst hW
  obtain ⟨φ, hφ, hloc⟩ := st.affine_basicOpen V g
  let ρ : Γ(X, V) →+* Γ(X, X.affineBasicOpen g) :=
    (X.presheaf.map (homOfLE (X.basicOpen_le g)).op).hom
  have := hq'.1
  obtain ⟨hdeg, hhom, -⟩ := degreeSet_comap_of_isLocalization (st.affine V).algebra_isGraded
    (st.affine (X.affineBasicOpen g)).algebra_isGraded ρ φ hφ g hloc q'
  have hpt : (st.affine V).IsPoint (q'.comap φ) := by
    refine ⟨Ideal.comap_isPrime _ _, hhom.1 hq'.2.1, ?_⟩
    show st.lam ∈ degreeSet (q'.comap φ)
    rw [hdeg]
    exact hq'.2.2
  refine ⟨q'.comap φ, hpt, ?_, pointTransfer_comap st V g φ hφ hloc q' hq'.1 _ hpt.1 rfl⟩
  have hPW : ((X.affineBasicOpen g).2.primeIdealOf ⟨x, hxW⟩).asIdeal.comap ρ =
      (V.2.primeIdealOf ⟨x, hxV⟩).asIdeal := pointTransfer_comap_primeIdealOf V g x hxV hxW
  have hcomm : φ.comp (algebraMap Γ(X, V) (st.affine V).algebra) =
      (algebraMap Γ(X, X.affineBasicOpen g) (st.affine (X.affineBasicOpen g)).algebra).comp ρ :=
    pointTransfer_phi_algebraMap st V g φ hφ
  rw [Ideal.comap_comap, hcomm, ← Ideal.comap_comap, hqx, hPW]

theorem pointTransfer_to_basicOpen (st : Stage X)
    (U : X.affineOpens) (a : Γ(X, U)) (W : X.affineOpens) (hW : W = X.affineBasicOpen a) (x : X)
    (hxU : x ∈ U.1) (hxW : x ∈ W.1) (q : Ideal (st.affine U).algebra)
    (hq : (st.affine U).IsPoint q)
    (hqx : q.comap (algebraMap Γ(X, U) (st.affine U).algebra) =
      (U.2.primeIdealOf ⟨x, hxU⟩).asIdeal) :
    ∃ (q' : Ideal (st.affine W).algebra) (hq' : (st.affine W).IsPoint q'),
      q'.comap (algebraMap Γ(X, W) (st.affine W).algebra) = (W.2.primeIdealOf ⟨x, hxW⟩).asIdeal ∧
      PointTransferCorr st U W q q' hq.1 hq'.1 := by
  subst hW
  obtain ⟨φ, hφ, hloc⟩ := st.affine_basicOpen U a
  let ρ : Γ(X, U) →+* Γ(X, X.affineBasicOpen a) :=
    (X.presheaf.map (homOfLE (X.basicOpen_le a)).op).hom
  have := hq.1
  have hPW : ((X.affineBasicOpen a).2.primeIdealOf ⟨x, hxW⟩).asIdeal.comap ρ =
      (U.2.primeIdealOf ⟨x, hxU⟩).asIdeal := pointTransfer_comap_primeIdealOf U a x hxU hxW
  have hcomm : φ.comp (algebraMap Γ(X, U) (st.affine U).algebra) =
      (algebraMap Γ(X, X.affineBasicOpen a) (st.affine (X.affineBasicOpen a)).algebra).comp ρ :=
    pointTransfer_phi_algebraMap st U a φ hφ
  letI : Algebra Γ(X, U) Γ(X, X.affineBasicOpen a) := ρ.toAlgebra
  have hlocR : IsLocalization.Away a Γ(X, X.affineBasicOpen a) :=
    (U.2 : IsAffineOpen U.1).isLocalization_basicOpen a
  have hu : algebraMap Γ(X, U) (st.affine U).algebra a ∉ q := by
    intro h
    have h1 : a ∈ q.comap (algebraMap Γ(X, U) (st.affine U).algebra) := h
    rw [hqx, ← hPW] at h1
    have hunit : IsUnit (ρ a) := IsLocalization.Away.algebraMap_isUnit a
    exact ((X.affineBasicOpen a).2.primeIdealOf ⟨x, hxW⟩).isPrime.ne_top
      (Ideal.eq_top_of_isUnit_mem _ h1 hunit)
  letI := φ.toAlgebra
  have := hloc
  have hdisj : Disjoint (Submonoid.powers (algebraMap Γ(X, U) (st.affine U).algebra a) :
      Set (st.affine U).algebra) (q : Set (st.affine U).algebra) := by
    rw [Set.disjoint_left]
    rintro _ ⟨n, rfl⟩ hn
    exact hu (hq.1.mem_of_pow_mem n hn)
  have hq'p : (q.map φ).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers _) _ q hq.1 hdisj
  have hcomap : (q.map φ).comap φ = q :=
    IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers _) _ hq.1 hdisj
  obtain ⟨hdeg, hhom, -⟩ := degreeSet_comap_of_isLocalization (st.affine U).algebra_isGraded
    (st.affine (X.affineBasicOpen a)).algebra_isGraded ρ φ hφ a hloc (q.map φ)
  rw [hcomap] at hdeg hhom
  have hpt : (st.affine (X.affineBasicOpen a)).IsPoint (q.map φ) := by
    refine ⟨hq'p, hhom.2 hq.2.1, ?_⟩
    show st.lam ∈ degreeSet (q.map φ)
    rw [← hdeg]
    exact hq.2.2
  refine ⟨q.map φ, hpt, ?_, pointTransfer_comap st U a φ hφ hloc (q.map φ) hq'p q hq.1 hcomap.symm⟩
  have h1 : ((q.map φ).comap (algebraMap Γ(X, X.affineBasicOpen a)
      (st.affine (X.affineBasicOpen a)).algebra)).comap (algebraMap Γ(X, U) Γ(X, X.affineBasicOpen a)) =
      ((X.affineBasicOpen a).2.primeIdealOf ⟨x, hxW⟩).asIdeal.comap
        (algebraMap Γ(X, U) Γ(X, X.affineBasicOpen a)) := by
    change ((q.map φ).comap (algebraMap Γ(X, X.affineBasicOpen a)
      (st.affine (X.affineBasicOpen a)).algebra)).comap ρ = _
    rw [Ideal.comap_comap, ← hcomm, ← Ideal.comap_comap, hcomap, hqx]
    exact hPW.symm
  have h2 := congrArg (Ideal.map (algebraMap Γ(X, U) Γ(X, X.affineBasicOpen a))) h1
  rwa [IsLocalization.map_under (Submonoid.powers a), IsLocalization.map_under (Submonoid.powers a)] at h2

theorem pointTransfer_exists_point_of_mem_inter (st : Stage X) (U V : X.affineOpens) (x : X)
    (hxU : x ∈ U.1) (hxV : x ∈ V.1) (q : Ideal (st.affine U).algebra) (hq : (st.affine U).IsPoint q)
    (hqx : q.comap (algebraMap Γ(X, U) (st.affine U).algebra) = (U.2.primeIdealOf ⟨x, hxU⟩).asIdeal) :
    ∃ (q' : Ideal (st.affine V).algebra) (hq' : (st.affine V).IsPoint q'),
      q'.comap (algebraMap Γ(X, V) (st.affine V).algebra) = (V.2.primeIdealOf ⟨x, hxV⟩).asIdeal ∧
      degreeSet q' = degreeSet q ∧
      haveI := hq.1
      haveI := hq'.1
      ∃ φ : Localization.AtPrime q ≃+* Localization.AtPrime q', ∀ j,
        φ (algebraMap (st.affine U).algebra (Localization.AtPrime q) ((st.affine U).tauElem j)) =
          algebraMap (st.affine V).algebra (Localization.AtPrime q') ((st.affine V).tauElem j) := by
  obtain ⟨a, b, hab, hxa⟩ := exists_basicOpen_le_affine_inter U.2 V.2 x ⟨hxU, hxV⟩
  have hW : X.affineBasicOpen a = X.affineBasicOpen b := Subtype.ext hab
  obtain ⟨q1, hq1, hq1x, c1⟩ := pointTransfer_to_basicOpen st U a _ rfl x hxU hxa q hq hqx
  obtain ⟨q2, hq2, hq2x, c2⟩ := pointTransfer_of_basicOpen st V b _ hW x hxV hxa q1 hq1 hq1x
  have c := pointTransferCorr_trans c1 (pointTransferCorr_symm c2)
  exact ⟨q2, hq2, hq2x, c.1, c.2⟩

end LargeCharacteristic.Mixed

end
