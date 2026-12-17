import LargeCharacteristic.Mixed.LogGerm.Compare
import LargeCharacteristic.Mixed.LogGerm.ConeDcParts
import LargeCharacteristic.Mixed.LogGerm.ConeStratumSteps
import LargeCharacteristic.Invariant.SepParamFinite
import LargeCharacteristic.LocalInvariant.CharSystem
import LargeCharacteristic.LocalInvariant.AdmissibleParameters
import LargeCharacteristic.LocalInvariant.AdmissibleTheta
import LargeCharacteristic.LocalInvariant.RingEquivTransport
import LargeCharacteristic.LocalInvariant.LengthBounds

noncomputable section

universe u

open scoped ENNReal Classical

open IsLocalRing

namespace LargeCharacteristic.Mixed

def coneDcEquiv {A κ K : Type*} [CommRing A] [Field κ] [Field K] (σ : Type) [Fintype σ]
    {n : ℕ} (α : A ≃+* MvPowerSeries (Fin n) κ) (β : κ ≃+* K) :
    MvPowerSeries σ A ≃+* MvPowerSeries (Fin (Fintype.card (σ ⊕ Fin n))) K :=
  (((RingEquiv.ofRingHom (MvPowerSeries.map α.toRingHom) (MvPowerSeries.map α.symm.toRingHom)
      (RingHom.ext fun F => MvPowerSeries.ext fun b => by simp)
      (RingHom.ext fun F => MvPowerSeries.ext fun b => by simp)).trans
    (coneStratumCurryEquiv σ (Fin n) κ)).trans
    (RingEquiv.ofRingHom (MvPowerSeries.map β.toRingHom) (MvPowerSeries.map β.symm.toRingHom)
      (RingHom.ext fun F => MvPowerSeries.ext fun b => by simp)
      (RingHom.ext fun F => MvPowerSeries.ext fun b => by simp))).trans
    (MvPowerSeries.renameEquiv K (Fintype.equivFin (σ ⊕ Fin n))).toRingEquiv

theorem coneDcEquiv_X {A κ K : Type*} [CommRing A] [Field κ] [Field K] {σ : Type}
    [Fintype σ] {n : ℕ} (α : A ≃+* MvPowerSeries (Fin n) κ) (β : κ ≃+* K) (v : σ) :
    coneDcEquiv σ α β (MvPowerSeries.X v) =
      MvPowerSeries.X (Fintype.equivFin (σ ⊕ Fin n) (Sum.inl v)) := by
  show MvPowerSeries.rename _ (MvPowerSeries.map β.toRingHom
    (coneStratumCurryEquiv σ (Fin n) κ (MvPowerSeries.map α.toRingHom (MvPowerSeries.X v)))) = _
  rw [MvPowerSeries.map_X, coneStratumCurryEquiv_X, MvPowerSeries.map_X, MvPowerSeries.rename_X]

theorem coneDcEquiv_C {A κ K : Type*} [CommRing A] [Field κ] [Field K] {σ : Type}
    [Fintype σ] {n : ℕ} (α : A ≃+* MvPowerSeries (Fin n) κ) (β : κ ≃+* K) (r : A) :
    coneDcEquiv σ α β (MvPowerSeries.C r) =
      MvPowerSeries.rename (Fintype.equivFin (σ ⊕ Fin n))
        (MvPowerSeries.map β.toRingHom (MvPowerSeries.rename
          (⇑(Function.Embedding.inr : Fin n ↪ σ ⊕ Fin n)) (α r))) := by
  show MvPowerSeries.rename _ (MvPowerSeries.map β.toRingHom
    (coneStratumCurryEquiv σ (Fin n) κ (MvPowerSeries.map α.toRingHom (MvPowerSeries.C r)))) = _
  rw [MvPowerSeries.map_C, coneStratumCurryEquiv_C]
  rfl

theorem coneDcEquiv_C_X {A κ K : Type*} [CommRing A] [Field κ] [Field K] {σ : Type}
    [Fintype σ] {n : ℕ} (α : A ≃+* MvPowerSeries (Fin n) κ) (β : κ ≃+* K) (i : Fin n) :
    coneDcEquiv σ α β (MvPowerSeries.C (α.symm (MvPowerSeries.X i))) =
      MvPowerSeries.X (Fintype.equivFin (σ ⊕ Fin n) (Sum.inr i)) := by
  rw [coneDcEquiv_C, RingEquiv.apply_symm_apply, MvPowerSeries.rename_X, MvPowerSeries.map_X,
    MvPowerSeries.rename_X]
  rfl

theorem coneDcEquiv_C_C {A κ K : Type*} [CommRing A] [Field κ] [Field K] {σ : Type}
    [Fintype σ] {n : ℕ} (α : A ≃+* MvPowerSeries (Fin n) κ) (β : κ ≃+* K) (k : κ) :
    coneDcEquiv σ α β (MvPowerSeries.C (α.symm (MvPowerSeries.C k))) = MvPowerSeries.C (β k) := by
  rw [coneDcEquiv_C, RingEquiv.apply_symm_apply, MvPowerSeries.rename_C, MvPowerSeries.map_C,
    MvPowerSeries.rename_C]
  rfl

theorem coneDcResidue_bijective {A κ Dc : Type*} [CommRing A] [IsLocalRing A] [Field κ]
    [CommRing Dc] [IsLocalRing Dc] {n : ℕ} (α : A ≃+* MvPowerSeries (Fin n) κ) (ι : A →+* Dc)
    (hres : ∀ z : Dc, ∃ c : A, z - ι c ∈ maximalIdeal Dc)
    (hmax : ∀ c : A, ι c ∈ maximalIdeal Dc ↔ c ∈ maximalIdeal A) :
    Function.Bijective ((residue Dc).comp (ι.comp (α.symm.toRingHom.comp MvPowerSeries.C))) := by
  refine ⟨RingHom.injective _, fun r => ?_⟩
  obtain ⟨z, rfl⟩ := residue_surjective r
  obtain ⟨c, hc⟩ := hres z
  refine ⟨MvPowerSeries.constantCoeff (α c), ?_⟩
  have hA : c - α.symm (MvPowerSeries.C (MvPowerSeries.constantCoeff (α c))) ∈ maximalIdeal A := by
    rw [mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    have hu' := hu.map α.toRingHom
    rw [RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, map_sub, RingEquiv.apply_symm_apply,
      MvPowerSeries.isUnit_iff_constantCoeff, map_sub, MvPowerSeries.constantCoeff_C, sub_self] at hu'
    exact not_isUnit_zero hu'
  have hD : z - ι (α.symm (MvPowerSeries.C (MvPowerSeries.constantCoeff (α c)))) ∈ maximalIdeal Dc := by
    have : z - ι (α.symm (MvPowerSeries.C (MvPowerSeries.constantCoeff (α c)))) =
        (z - ι c) + ι (c - α.symm (MvPowerSeries.C (MvPowerSeries.constantCoeff (α c)))) := by
      rw [map_sub]; ring
    rw [this]
    exact Ideal.add_mem _ hc ((hmax _).2 hA)
  simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
  rw [eq_comm, ← sub_eq_zero, ← map_sub, residue_eq_zero_iff]
  exact hD

theorem coneDc_maximalIdeal_eq {A κ : Type*} [CommRing A] [IsLocalRing A] [Field κ] {n : ℕ}
    (α : A ≃+* MvPowerSeries (Fin n) κ) :
    maximalIdeal A = Ideal.span (Set.range fun i => α.symm (MvPowerSeries.X i)) := by
  apply le_antisymm
  · intro z hz
    have h1 : α z ∈ maximalIdeal (MvPowerSeries (Fin n) κ) := by
      rw [mem_maximalIdeal, mem_nonunits_iff] at hz ⊢
      intro hu
      exact hz (by simpa using hu.map α.symm.toRingHom)
    rw [lengthBounds_maximalIdeal_eq_span] at h1
    have h2 := Ideal.mem_map_of_mem α.symm.toRingHom h1
    rw [Ideal.map_span] at h2
    simp only [RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, RingEquiv.symm_apply_apply] at h2
    convert h2 using 2
    ext y
    simp
  · rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    have hu' := hu.map α.toRingHom
    simp only [RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, RingEquiv.apply_symm_apply,
      MvPowerSeries.isUnit_iff_constantCoeff, MvPowerSeries.constantCoeff_X] at hu'
    exact not_isUnit_zero hu'

theorem coneDc_isProjection {A κ Dc : Type*} [CommRing A] [IsLocalRing A] [Field κ]
    [CommRing Dc] [IsLocalRing Dc] {σ : Type} [Fintype σ] {n : ℕ}
    (α : A ≃+* MvPowerSeries (Fin n) κ) (β : κ ≃+* ResidueField Dc)
    (ψ : MvPowerSeries σ A →+* Dc)
    (hβ : ∀ k, β k = residue Dc (ψ (MvPowerSeries.C (α.symm (MvPowerSeries.C k)))))
    (hX : ∀ v, ψ (MvPowerSeries.X v) ∈ maximalIdeal Dc)
    (hC : ∀ c ∈ maximalIdeal A, ψ (MvPowerSeries.C c) ∈ maximalIdeal Dc)
    (hfin : ψ.Finite) (htf : ∀ r h, r ≠ 0 → ψ r * h = 0 → h = 0) :
    IsProjection Dc (ψ.comp (coneDcEquiv σ α β).symm.toRingHom) ∧
      IsTorsionFreeVia Dc (ψ.comp (coneDcEquiv σ α β).symm.toRingHom) ∧
      projectionIdeal Dc (ψ.comp (coneDcEquiv σ α β).symm.toRingHom) =
        Ideal.span (Set.range fun v => ψ (MvPowerSeries.X v)) ⊔
          (maximalIdeal A).map (ψ.comp MvPowerSeries.C) := by
  set Φ := coneDcEquiv σ α β with hΦ
  set eq := Fintype.equivFin (σ ⊕ Fin n)
  have hXl : ∀ v, Φ.symm (MvPowerSeries.X (eq (Sum.inl v))) = MvPowerSeries.X v := fun v => by
    rw [RingEquiv.symm_apply_eq, hΦ, coneDcEquiv_X]
  have hXr : ∀ i, Φ.symm (MvPowerSeries.X (eq (Sum.inr i))) =
      MvPowerSeries.C (α.symm (MvPowerSeries.X i)) := fun i => by
    rw [RingEquiv.symm_apply_eq, hΦ, coneDcEquiv_C_X]
  have hαX : ∀ i, α.symm (MvPowerSeries.X i) ∈ maximalIdeal A := fun i => by
    rw [coneDc_maximalIdeal_eq α]
    exact Ideal.subset_span ⟨i, rfl⟩
  have hφX : ∀ t, ψ (Φ.symm (MvPowerSeries.X t)) ∈ maximalIdeal Dc := by
    intro t
    obtain ⟨t', rfl⟩ := eq.surjective t
    rcases t' with v | i
    · rw [hXl]; exact hX v
    · rw [hXr]; exact hC _ (hαX i)
  have hspan : projectionIdeal Dc (ψ.comp Φ.symm.toRingHom) =
      Ideal.span (Set.range fun v => ψ (MvPowerSeries.X v)) ⊔
        (maximalIdeal A).map (ψ.comp MvPowerSeries.C) := by
    apply le_antisymm
    · rw [projectionIdeal, Ideal.span_le]
      rintro _ ⟨t, rfl⟩
      obtain ⟨t', rfl⟩ := eq.surjective t
      simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
      rcases t' with v | i
      · rw [hXl]; exact Ideal.mem_sup_left (Ideal.subset_span ⟨v, rfl⟩)
      · rw [hXr]
        exact Ideal.mem_sup_right (Ideal.mem_map_of_mem (ψ.comp MvPowerSeries.C) (hαX i))
    · refine sup_le ?_ ?_
      · rw [Ideal.span_le]
        rintro _ ⟨v, rfl⟩
        refine Ideal.subset_span ⟨eq (Sum.inl v), ?_⟩
        simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
        rw [hXl]
      · rw [coneDc_maximalIdeal_eq α, Ideal.map_span, Ideal.span_le]
        rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
        refine Ideal.subset_span ⟨eq (Sum.inr i), ?_⟩
        simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
        rw [hXr]
  have hinj : Function.Injective (ψ.comp Φ.symm.toRingHom) := by
    intro v v' h
    by_contra hne
    have h0 : Φ.symm (v - v') ≠ 0 := by
      rw [map_sub]; exact sub_ne_zero.2 fun h' => hne (Φ.symm.injective h')
    have h1 : ψ (Φ.symm (v - v')) * 1 = 0 := by
      simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom] at h
      rw [mul_one, map_sub, map_sub, h, sub_self]
    exact one_ne_zero (htf _ 1 h0 h1)
  refine ⟨⟨hinj, ⟨fun v hv => ?_⟩, fun c => ?_, ?_⟩, fun v d hvd => ?_, hspan⟩
  · by_contra hnu
    have hc : MvPowerSeries.constantCoeff v = 0 := by
      rw [MvPowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero, not_not] at hnu
      exact hnu
    have hmem := Ideal.mem_map_of_mem (ψ.comp Φ.symm.toRingHom)
      (LocalInvariant.admissibleTheta_mem_span_X hc)
    rw [Ideal.map_span] at hmem
    have hle : Ideal.span ((ψ.comp Φ.symm.toRingHom) '' Set.range MvPowerSeries.X) ≤
        maximalIdeal Dc := by
      rw [Ideal.span_le]
      rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
      exact hφX t
    exact (mem_maximalIdeal _).1 (hle hmem) hv
  · obtain ⟨k, rfl⟩ := β.surjective c
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
    have : Φ.symm (MvPowerSeries.C (β k)) = MvPowerSeries.C (α.symm (MvPowerSeries.C k)) := by
      rw [RingEquiv.symm_apply_eq, hΦ, coneDcEquiv_C_C]
    rw [this, hβ]
  · exact hfin.comp (RingHom.Finite.of_surjective _ Φ.symm.surjective)
  · by_cases hv : v = 0
    · exact Or.inl hv
    · refine Or.inr (htf (Φ.symm v) d ?_ hvd)
      rwa [ne_eq, map_eq_zero_iff _ Φ.symm.injective]

theorem coneDc_charpoly_transport {W V Dc : Type*} [CommRing W] [IsDomain W] [CommRing V]
    [IsDomain V] [CommRing Dc] (Φ : W ≃+* V) (ψ : W →+* Dc) (hfin : ψ.Finite) (z : Dc) :
    letI := ψ.toAlgebra
    letI := (ψ.comp Φ.symm.toRingHom).toAlgebra
    letI := Φ.toRingHom.toAlgebra
    haveI : Module.Finite W Dc := hfin
    haveI : Module.Finite V Dc := hfin.comp (RingHom.Finite.of_surjective _ Φ.symm.surjective)
    genericCharpoly V Dc z =
      (genericCharpoly W Dc z).map (ClassDDTransport.fracMap (R := W) (R' := V) Φ.injective) := by
  let := ψ.toAlgebra
  let := (ψ.comp Φ.symm.toRingHom).toAlgebra
  let := Φ.toRingHom.toAlgebra
  have : Module.Finite W Dc := hfin
  have : Module.Finite V Dc := hfin.comp (RingHom.Finite.of_surjective _ Φ.symm.surjective)
  have : IsScalarTower W V Dc := IsScalarTower.of_algebraMap_eq fun w => by
    show ψ w = ψ (Φ.symm (Φ w))
    rw [RingEquiv.symm_apply_apply]
  exact ClassDDTransport.genericCharpoly_eq_of_bijective (R := W) (R' := V) (E := Dc) (E' := Dc)
    Φ.bijective (AlgEquiv.refl) z

theorem coneDc_system_roots {D : Type u} [CommRing D] [IsLocalRing D] {s : ℕ} {e : Fin s → D}
    {p₀ N₀ m a f : ℕ} {x : Fin m → D} {Y : Fin a → D} {u : Fin f → D} {N : ℕ} {nY : Fin a → ℕ}
    {nE : Fin s → ℕ} (hS : IsLogConeData (e := e) p₀ N₀ x Y u N nY nE)
    [IsDomain (logConeBase x Y e N nY nE)]
    {F : MonicSystem (MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE)) (Fin m)}
    (hF : IsLogConeSystem x Y e N nY nE F) {L : Type*} [Field L]
    (j : FractionRing (MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE)) →+* L)
    (θ : L) (i : Fin m) (hfin : (logGrRedConeMap x Y e N nY nE).toRingHom.Finite) :
    letI := (logGrRedConeMap x Y e N nY nE).toRingHom.toAlgebra
    haveI : Module.Finite (MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE))
      (logGrRed x Y e N nY nE) := hfin
    (Polynomial.eval₂ j θ ((F.f i).map (algebraMap _ (FractionRing _))) = 0 ↔
      Polynomial.eval₂ j θ (genericCharpoly (MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE))
        (logGrRed x Y e N nY nE) (logGrRedMk x Y e N nY nE (logConeX x Y e N nY nE i))) = 0) := by
  let R := MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE)
  let E := logGr x Y e N nY nE
  let iE : Algebra R E := (logConeMap x Y e N nY nE).toAlgebra
  let mE : Module R E := iE.toModule
  have hfinE : Module.Finite R E := logConeMap_finite hS
  let iQ : Algebra R (E ⧸ nilradical E) := Ideal.Quotient.algebra R
  let mQ : Module R (E ⧸ nilradical E) := iQ.toModule
  have hfinQ : Module.Finite R (E ⧸ nilradical E) :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ R (nilradical E)).toLinearMap
      Ideal.Quotient.mk_surjective
  have hchi : (F.f i).map (algebraMap R (FractionRing R)) =
      genericCharpoly R E (logConeX x Y e N nY nE i) := by
    rw [hF.map_eq i, logConeCharpoly, dif_pos hfinE]
  rw [hchi, nil_charpoly_quotient_roots (nilradical E) le_rfl j (logConeX x Y e N nY nE i) θ]
  let iG : Algebra R (logGrRed x Y e N nY nE) := (logGrRedConeMap x Y e N nY nE).toRingHom.toAlgebra
  let mG : Module R (logGrRed x Y e N nY nE) := iG.toModule
  have : Module.Finite R (logGrRed x Y e N nY nE) := hfin
  have hc : ∀ r : R, (Ideal.Quotient.mk (nilradical E) (algebraMap R E r) : logGrRed x Y e N nY nE) =
      algebraMap R (logGrRed x Y e N nY nE) r := by
    intro r
    show (logGrRedMk x Y e N nY nE).comp (logConeMap x Y e N nY nE) r =
      (logGrRedConeMap x Y e N nY nE).toRingHom r
    congr 1
    refine MvPolynomial.ringHom_ext (fun c => ?_) (fun v => ?_)
    · simp only [RingHom.comp_apply, logConeMap, MvPolynomial.eval₂Hom_C, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, logGrRedConeMap, MvPolynomial.aeval_C]
      rfl
    · simp only [RingHom.comp_apply, logConeMap, MvPolynomial.eval₂Hom_X', AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, logGrRedConeMap, MvPolynomial.aeval_X]
  let σE : (E ⧸ nilradical E) ≃ₐ[R] logGrRed x Y e N nY nE :=
    AlgEquiv.ofRingEquiv (f := RingEquiv.refl (E ⧸ nilradical E)) fun r => hc r
  have h : genericCharpoly R (logGrRed x Y e N nY nE)
      (logGrRedMk x Y e N nY nE (logConeX x Y e N nY nE i)) =
      genericCharpoly R (E ⧸ nilradical E) (Ideal.Quotient.mk _ (logConeX x Y e N nY nE i)) :=
    ClassDDTransport.genericCharpoly_algEquiv σE (Ideal.Quotient.mk _ (logConeX x Y e N nY nE i))
  rw [h]

theorem coneDc_eval_surjective {W V H Dc P : Type*} [CommRing W] [CommRing V] [CommRing H]
    [CommRing Dc] [CommRing P] {ι₀ : Type*} (ψ : W →+* Dc) (Φ : W ≃+* V) (ι : H →+* Dc)
    (φ₀ : P →+* H) (c : P →+* W) (xH : ι₀ → H) (hψ : ψ.comp c = ι.comp φ₀)
    (hspan : letI := ψ.toModule; ∀ z : Dc, z ∈ Submodule.span W (Set.range ι))
    (hsurj : Function.Surjective (MvPolynomial.eval₂Hom φ₀ xH)) :
    Function.Surjective (MvPolynomial.eval₂Hom (ψ.comp Φ.symm.toRingHom) (ι ∘ xH)) := by
  intro z
  let _ := ψ.toModule
  have hψφ : ∀ r, ψ r = (ψ.comp Φ.symm.toRingHom) (Φ r) := fun r => by
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
      RingEquiv.symm_apply_apply]
  have hcomp : (ψ.comp Φ.symm.toRingHom).comp (Φ.toRingHom.comp c) = ι.comp φ₀ := by
    rw [← hψ]
    exact RingHom.ext fun p => (hψφ _).symm
  suffices hR : z ∈ (MvPolynomial.eval₂Hom (ψ.comp Φ.symm.toRingHom) (ι ∘ xH)).range by
    obtain ⟨Q, hQ⟩ := hR
    exact ⟨Q, hQ⟩
  refine Submodule.span_induction
    (p := fun z _ => z ∈ (MvPolynomial.eval₂Hom (ψ.comp Φ.symm.toRingHom) (ι ∘ xH)).range)
    ?_ ?_ ?_ ?_ (hspan z)
  · rintro _ ⟨h, rfl⟩
    obtain ⟨Q, rfl⟩ := hsurj h
    refine ⟨Q.map (Φ.toRingHom.comp c), ?_⟩
    rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_map, MvPolynomial.coe_eval₂Hom,
      MvPolynomial.eval₂_comp_left, hcomp]
  · exact Subring.zero_mem _
  · intro _ _ _ _ h1 h2
    exact Subring.add_mem _ h1 h2
  · intro r z' _ hz'
    show ψ r * z' ∈ _
    refine Subring.mul_mem _ ⟨MvPolynomial.C (Φ r), ?_⟩ hz'
    rw [MvPolynomial.eval₂Hom_C, hψφ]

theorem coneDc_roots {σ τ : Type} [Fintype τ] {A Dc G : Type*} [CommRing A] [IsDomain A]
    [IsDomain (MvPowerSeries σ A)] [CommRing Dc] [IsLocalRing Dc] [CommRing G] {m : ℕ}
    (Φ : MvPowerSeries σ A ≃+* MvPowerSeries τ (ResidueField Dc))
    (ψ : MvPowerSeries σ A →+* Dc) (hfin : ψ.Finite)
    (φ₀ : MvPolynomial σ A →+* G) (hfinG : φ₀.Finite) (ιG : G →+* Dc) (xG : Fin m → G)
    (hchi : letI := ψ.toAlgebra; letI := φ₀.toAlgebra;
      haveI : Module.Finite (MvPowerSeries σ A) Dc := hfin;
      haveI : Module.Finite (MvPolynomial σ A) G := hfinG;
      ∀ h : G, genericCharpoly (MvPowerSeries σ A) Dc (ιG h) =
        (genericCharpoly (MvPolynomial σ A) G h).map (coneFracMap σ A))
    (F : MonicSystem (MvPolynomial σ A) (Fin m))
    (hsys : letI := φ₀.toAlgebra;
      haveI : Module.Finite (MvPolynomial σ A) G := hfinG;
      ∀ (j : FractionRing (MvPolynomial σ A) →+*
        AlgebraicClosure (FractionRing (MvPowerSeries τ (ResidueField Dc))))
        (θ : AlgebraicClosure (FractionRing (MvPowerSeries τ (ResidueField Dc)))) (i : Fin m),
        (Polynomial.eval₂ j θ ((F.f i).map (algebraMap _ (FractionRing _))) = 0 ↔
          Polynomial.eval₂ j θ (genericCharpoly (MvPolynomial σ A) G (xG i)) = 0))
    (fc : MonicSystem (MvPowerSeries τ (ResidueField Dc)) (Fin m))
    (hfc : IsCharacteristicSystem Dc (ψ.comp Φ.symm.toRingHom) (fun i => ιG (xG i)) fc)
    (i : Fin m) (θ : AlgebraicClosure (FractionRing (MvPowerSeries τ (ResidueField Dc)))) :
    θ ∈ ((fc.f i).map (algebraMap (MvPowerSeries τ (ResidueField Dc))
        (AlgebraicClosure (FractionRing (MvPowerSeries τ (ResidueField Dc)))))).roots ↔
      θ ∈ (((F.f i).map (Φ.toRingHom.comp MvPolynomial.coeToMvPowerSeries.ringHom)).map
        (algebraMap (MvPowerSeries τ (ResidueField Dc))
          (AlgebraicClosure (FractionRing (MvPowerSeries τ (ResidueField Dc)))))).roots := by
  have : IsDomain (MvPowerSeries τ (ResidueField Dc)) := NoZeroDivisors.to_isDomain _
  have hVL : algebraMap (MvPowerSeries τ (ResidueField Dc)) (AlgebraicClosure (FractionRing (MvPowerSeries τ (ResidueField Dc)))) = (algebraMap (FractionRing (MvPowerSeries τ (ResidueField Dc))) (AlgebraicClosure (FractionRing (MvPowerSeries τ (ResidueField Dc))))).comp (algebraMap (MvPowerSeries τ (ResidueField Dc)) (FractionRing (MvPowerSeries τ (ResidueField Dc)))) :=
    IsScalarTower.algebraMap_eq (MvPowerSeries τ (ResidueField Dc)) (FractionRing (MvPowerSeries τ (ResidueField Dc))) (AlgebraicClosure (FractionRing (MvPowerSeries τ (ResidueField Dc))))
  have hroot : ∀ p : Polynomial (MvPowerSeries τ (ResidueField Dc)), p.Monic →
      (θ ∈ (p.map (algebraMap (MvPowerSeries τ (ResidueField Dc)) (AlgebraicClosure (FractionRing (MvPowerSeries τ (ResidueField Dc)))))).roots ↔ p.eval₂ (algebraMap (MvPowerSeries τ (ResidueField Dc)) (AlgebraicClosure (FractionRing (MvPowerSeries τ (ResidueField Dc))))) θ = 0) := fun p hp => by
    rw [Polynomial.mem_roots (hp.map _).ne_zero, Polynomial.IsRoot, Polynomial.eval_map]
  rw [hroot _ (fc.monic i), hroot _ ((F.monic i).map _), Polynomial.eval₂_map]
  let iW : Algebra (MvPowerSeries σ A) Dc := ψ.toAlgebra
  let iV : Algebra (MvPowerSeries τ (ResidueField Dc)) Dc := (ψ.comp Φ.symm.toRingHom).toAlgebra
  let iWV : Algebra (MvPowerSeries σ A) (MvPowerSeries τ (ResidueField Dc)) := Φ.toRingHom.toAlgebra
  let iP : Algebra (MvPolynomial σ A) G := φ₀.toAlgebra
  have hfW : Module.Finite (MvPowerSeries σ A) Dc := hfin
  have hfV : Module.Finite (MvPowerSeries τ (ResidueField Dc)) Dc := hfin.comp (RingHom.Finite.of_surjective _ Φ.symm.surjective)
  have hfP : Module.Finite (MvPolynomial σ A) G := hfinG
  let jL : FractionRing (MvPolynomial σ A) →+* (AlgebraicClosure (FractionRing (MvPowerSeries τ (ResidueField Dc)))) := (algebraMap (FractionRing (MvPowerSeries τ (ResidueField Dc))) (AlgebraicClosure (FractionRing (MvPowerSeries τ (ResidueField Dc))))).comp
    ((ClassDDTransport.fracMap (R := MvPowerSeries σ A) (R' := (MvPowerSeries τ (ResidueField Dc))) Φ.injective).comp
      (coneFracMap σ A))
  have hj : (algebraMap (MvPowerSeries τ (ResidueField Dc)) (AlgebraicClosure (FractionRing (MvPowerSeries τ (ResidueField Dc))))).comp (Φ.toRingHom.comp MvPolynomial.coeToMvPowerSeries.ringHom) =
      jL.comp (algebraMap (MvPolynomial σ A) (FractionRing (MvPolynomial σ A))) := by
    refine RingHom.ext fun p => ?_
    simp only [jL, RingHom.comp_apply, coneFracMap, IsFractionRing.lift_algebraMap]
    have h := ClassDDTransport.fracMap_algebraMap (R := MvPowerSeries σ A)
      (R' := (MvPowerSeries τ (ResidueField Dc))) Φ.injective (MvPolynomial.coeToMvPowerSeries.ringHom p)
    refine (?_ : _ = algebraMap (FractionRing (MvPowerSeries τ (ResidueField Dc)))
      (AlgebraicClosure (FractionRing (MvPowerSeries τ (ResidueField Dc))))
        (algebraMap (MvPowerSeries τ (ResidueField Dc)) (FractionRing (MvPowerSeries τ (ResidueField Dc)))
          (Φ (MvPolynomial.coeToMvPowerSeries.ringHom p)))).trans (congrArg _ h.symm)
    rw [hVL]
    rfl
  have hLHS : (fc.f i).eval₂ (algebraMap (MvPowerSeries τ (ResidueField Dc)) (AlgebraicClosure (FractionRing (MvPowerSeries τ (ResidueField Dc))))) θ =
      (genericCharpoly (MvPolynomial σ A) G (xG i)).eval₂ jL θ := by
    rw [hVL, ← Polynomial.eval₂_map, hfc.map_eq i, projectionCharpoly, dif_pos hfV,
      coneDc_charpoly_transport Φ ψ hfin, hchi, Polynomial.eval₂_map, Polynomial.eval₂_map]
    rfl
  rw [hLHS, hj, ← Polynomial.eval₂_map (p := F.f i)]
  exact (hsys jL θ i).symm

section ConeDc

variable {D : Type u} [CommRing D] [IsLocalRing D] {s : ℕ} {e : Fin s → D} {p₀ N₀ : ℕ}
  {Ng : ℕ} (g : Gauge Ng) {m a f : ℕ} {x : Fin m → D} {Y : Fin a → D} {u : Fin f → D}
  {w : Fin a → ℚ} {N : ℕ} {nY : Fin a → ℕ} {nE : Fin s → ℕ}

theorem logConeDc_exists (hS : IsLogConeSetting (e := e) g p₀ N₀ x Y u w N nY nE)
    [NeZero Ng] (hNg : Ng = N₀) (hg : g.Good (ringChar (ResidueField D)))
    (hpos : ∀ j, 0 < nE j) [IsDomain (logConeBase x Y e N nY nE)]
    (G'' : Subalgebra D (logGrRed x Y e N nY nE))
    (hG₁ : Function.Bijective (MvPolynomial.eval₂Hom G''.val.toRingHom (logGrRedE x Y e N nY nE)))
    (hG₂ : Function.Bijective ((Ideal.Quotient.mk (Ideal.span (Set.range (logGrRedE x Y e N nY nE)))).comp
      G''.val.toRingHom))
    (F : MonicSystem (MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE)) (Fin m))
    (hF : IsLogConeSystem x Y e N nY nE F) :
    ∃ (Dc : Type u) (_ : CommRing Dc) (_ : IsLocalRing Dc),
      IsClassDD Dc ∧ ringKrullDim Dc < (N₀ : WithBot ℕ∞) ∧
      ringChar (ResidueField Dc) = ringChar (ResidueField D) ∧
      ClassDD.inv Dc g ≤ logInv1 D e g ∧
      ∃ (τ : Type) (_ : Fintype τ)
        (Φ : MvPowerSeries (LogConeVar a nE) (logConeBase x Y e N nY nE) ≃+*
          MvPowerSeries τ (ResidueField Dc))
        (φ : MvPowerSeries τ (ResidueField Dc) →+* Dc) (xc : Fin m → Dc)
        (fc : MonicSystem (MvPowerSeries τ (ResidueField Dc)) (Fin m)),
        IsReductionProjection Dc φ ∧
        Function.Surjective (MvPolynomial.eval₂Hom φ xc) ∧
        IsCharacteristicSystem Dc φ xc fc ∧
        ∀ (i : Fin m) (θ : AlgebraicClosure (FractionRing (MvPowerSeries τ (ResidueField Dc)))),
          θ ∈ ((fc.f i).map (algebraMap (MvPowerSeries τ (ResidueField Dc))
              (AlgebraicClosure (FractionRing (MvPowerSeries τ (ResidueField Dc)))))).roots ↔
            θ ∈ (((F.f i).map (Φ.toRingHom.comp MvPolynomial.coeToMvPowerSeries.ringHom)).map
              (algebraMap (MvPowerSeries τ (ResidueField Dc))
                (AlgebraicClosure (FractionRing (MvPowerSeries τ (ResidueField Dc)))))).roots := by
  classical
  have hD := hS.germ
  have := hD.isNoetherianRing
  have : IsAdicComplete (maximalIdeal D) D := hD.isAdicComplete
  obtain ⟨hPprime, κ', _, ⟨α⟩⟩ := logConeBase_equiv hS.toIsLogConeData
  have hPtop : RingHom.ker (algebraMap D (logGr x Y e N nY nE)) ≠ ⊤ := hPprime.ne_top
  have : IsLocalRing (logConeBase x Y e N nY nE) := sepFinite_quotient_isLocalRing _ hPtop
  have : IsAdicComplete (maximalIdeal (logConeBase x Y e N nY nE)) (logConeBase x Y e N nY nE) :=
    sepFinite_quotient_isAdicComplete _ hPtop
  have : IsDomain (MvPowerSeries (LogConeVar a nE) (logConeBase x Y e N nY nE)) :=
    NoZeroDivisors.to_isDomain _
  obtain ⟨hcd, hsurjx⟩ := logGrRed_isConeCompletionData hS.toIsLogConeData
  obtain ⟨hloc, hnoeth, hcompl, ψ, hψ, hfin, htf⟩ :=
    coneCompletion_structure (logGrRedGrading x Y e N nY nE) hcd
  obtain ⟨hres, hmax, hposdeg, hspan, hchi⟩ :=
    coneCompletion_baseChange (logGrRedGrading x Y e N nY nE) hcd ψ hψ hfin
  let ι : logConeBase x Y e N nY nE →+* coneCompletion (logGrRedGrading x Y e N nY nE) :=
    (algebraMap (logGrRed x Y e N nY nE) _).comp
      (algebraMap (logConeBase x Y e N nY nE) (logGrRed x Y e N nY nE))
  have hψC : ∀ c, ψ (MvPowerSeries.C c) = ι c := fun c => by
    have h := congrArg (fun q => q (MvPolynomial.C c)) hψ
    simpa [MvPolynomial.coe_C, ι] using h
  have hψX : ∀ v, ψ (MvPowerSeries.X v) = algebraMap (logGrRed x Y e N nY nE) _
      (logGrRedConeMap x Y e N nY nE (MvPolynomial.X v)) := fun v => by
    have h := congrArg (fun q => q (MvPolynomial.X v)) hψ
    simpa [MvPolynomial.coe_X] using h
  have hbij := coneDcResidue_bijective α ι hres hmax
  let β : κ' ≃+* ResidueField (coneCompletion (logGrRedGrading x Y e N nY nE)) :=
    RingEquiv.ofBijective _ hbij
  have hβ : ∀ k, β k = residue _ (ψ (MvPowerSeries.C (α.symm (MvPowerSeries.C k)))) := fun k => by
    rw [hψC]; rfl
  have hXm : ∀ v, ψ (MvPowerSeries.X v) ∈ maximalIdeal _ := fun v => by
    rw [hψX]; exact hposdeg _ _ (hcd.deg_pos v) (hcd.map_X v)
  have hCm : ∀ c ∈ maximalIdeal (logConeBase x Y e N nY nE), ψ (MvPowerSeries.C c) ∈ maximalIdeal _ :=
    fun c hc => by rw [hψC]; exact (hmax c).2 hc
  obtain ⟨hproj, htfv, hpideal⟩ := coneDc_isProjection α β ψ hβ hXm hCm hfin htf
  let Φ := coneDcEquiv (LogConeVar a nE) α β
  let φ := ψ.comp Φ.symm.toRingHom
  have hmD : (maximalIdeal D).map (Ideal.Quotient.mk (RingHom.ker (algebraMap D (logGr x Y e N nY nE)))) =
      maximalIdeal (logConeBase x Y e N nY nE) :=
    map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective
  let ιD : D →+* coneCompletion (logGrRedGrading x Y e N nY nE) := ι.comp (Ideal.Quotient.mk _)
  have hιD : IsLocalHom ιD := ⟨fun d hd => by
    by_contra hnu
    have h1 : Ideal.Quotient.mk (RingHom.ker (algebraMap D (logGr x Y e N nY nE))) d ∈
        maximalIdeal (logConeBase x Y e N nY nE) :=
      hmD ▸ Ideal.mem_map_of_mem _ ((mem_maximalIdeal d).2 hnu)
    exact (mem_maximalIdeal _).1 ((hmax _).2 h1) hd⟩
  have hinf : Infinite (ResidueField (coneCompletion (logGrRedGrading x Y e N nY nE))) := by
    have := hD.infinite_residueField
    exact Infinite.of_injective _ (ResidueField.map ιD).injective
  have hcharD : ringChar (ResidueField (coneCompletion (logGrRedGrading x Y e N nY nE))) =
      ringChar (ResidueField D) := by
    have h2 : CharP (ResidueField (coneCompletion (logGrRedGrading x Y e N nY nE)))
        (ringChar (ResidueField D)) :=
      (RingHom.charP_iff_charP (ResidueField.map ιD) _).1 (ringChar.charP _)
    exact ringChar.eq_iff.2 h2
  have hdim : ringKrullDim (coneCompletion (logGrRedGrading x Y e N nY nE)) < (N₀ : WithBot ℕ∞) := by
    rw [LocalInvariant.admissibleParameters_ringKrullDim hproj]
    obtain ⟨n0, hn0, hdimD, -⟩ := hD.equidimensional
    have hdD := hS.lift.2.1
    rw [hdimD] at hdD
    have h0 : n0 = a + f + s := by exact_mod_cast hdD
    have h1 : (Finset.univ.filter fun j => 0 < nE j) = Finset.univ :=
      Finset.filter_true_of_mem fun j _ => hpos j
    have h2 : (Finset.univ.filter fun j => nE j = 0) = ∅ :=
      Finset.filter_false_of_mem fun j _ => (hpos j).ne'
    have hcard : Fintype.card (Fin (Fintype.card (LogConeVar a nE ⊕
        Fin (f + (Finset.univ.filter fun j => nE j = 0).card)))) = a + f + s := by
      simp only [Fintype.card_fin, Fintype.card_sum, Fintype.card_subtype, h1, h2,
        Finset.card_univ, Finset.card_empty]
      omega
    rw [hcard]
    exact_mod_cast (show a + f + s < N₀ by omega)
  have hDD : IsClassDD (coneCompletion (logGrRedGrading x Y e N nY nE)) :=
    ⟨hnoeth, hcompl, hinf, ⟨_, φ, hproj, htfv⟩⟩
  obtain ⟨k, hk⟩ := logConeDc_reduction g hS hNg hg hpos G'' hG₁ hG₂ ψ hψ
  have hideal : (maximalIdeal D).map ((ψ.comp MvPowerSeries.C).comp
      (Ideal.Quotient.mk (RingHom.ker (algebraMap D (logGr x Y e N nY nE))))) =
      (maximalIdeal (logConeBase x Y e N nY nE)).map (ψ.comp MvPowerSeries.C) := by
    rw [← Ideal.map_map, hmD]
  have hred : IsReductionProjection (coneCompletion (logGrRedGrading x Y e N nY nE)) φ := by
    refine ⟨hproj, k, ?_⟩
    rw [hpideal, ← hideal]
    exact hk
  let xc : Fin m → coneCompletion (logGrRedGrading x Y e N nY nE) := fun i =>
    algebraMap (logGrRed x Y e N nY nE) _ (logGrRedMk x Y e N nY nE (logConeX x Y e N nY nE i))
  obtain ⟨fc, hfc⟩ := LocalInvariant.exists_isCharacteristicSystem hproj xc
  refine ⟨coneCompletion (logGrRedGrading x Y e N nY nE), inferInstance, hloc, hDD, hdim, hcharD,
    logConeDc_inv_le g hS hNg hg hpos G'' hG₁ hG₂, _, inferInstance, Φ, φ, xc, fc, hred, ?_, hfc, ?_⟩
  · exact coneDc_eval_surjective ψ Φ (algebraMap (logGrRed x Y e N nY nE) _)
      (logGrRedConeMap x Y e N nY nE).toRingHom MvPolynomial.coeToMvPowerSeries.ringHom
      (fun i => logGrRedMk x Y e N nY nE (logConeX x Y e N nY nE i)) hψ hspan hsurjx
  · intro i θ
    exact coneDc_roots Φ ψ hfin (logGrRedConeMap x Y e N nY nE).toRingHom hcd.finite
      (algebraMap (logGrRed x Y e N nY nE) _)
      (fun i => logGrRedMk x Y e N nY nE (logConeX x Y e N nY nE i)) hchi F
      (fun j θ i => coneDc_system_roots hS.toIsLogConeData hF j θ i hcd.finite) fc hfc i θ

end ConeDc

end LargeCharacteristic.Mixed

end
