import LargeCharacteristic.Mixed.LogGerm.DropStratum
import LargeCharacteristic.Mixed.LogGerm.DropLevel
import LargeCharacteristic.Mixed.LogGerm.ConeStratumSteps
import LargeCharacteristic.Mixed.LogGerm.StratumInv
import LargeCharacteristic.LocalInvariant.AdmissibleParameters
import LargeCharacteristic.Foundations.FiniteAlgebraProduct
import LargeCharacteristic.Foundations.Substitution
import LargeCharacteristic.Mixed.LogGerm.DropInvResidue
import LargeCharacteristic.Mixed.LogGerm.DropInvMaps
import LargeCharacteristic.Invariant.SepParamFinite

noncomputable section

universe u

open scoped ENNReal Classical

open IsLocalRing

namespace LargeCharacteristic.Mixed

section DropInv

variable {D : Type u} [CommRing D] [IsLocalRing D] {s m a f : ℕ} {x : Fin m → D} {Y : Fin a → D}
  {e : Fin s → D} {N : ℕ} {nY : Fin a → ℕ} {nE : Fin s → ℕ}

variable {p₀ d : ℕ} {g : Gauge (d + 2)} {u : Fin f → D} {w : Fin a → ℚ}

theorem logDropInv_residue (hS : IsLogDropData (e := e) p₀ d g x Y u w N nY nE)
    [(logVertexIdeal x Y e N nY nE).IsPrime]
    [IsNoetherianRing (Localization.AtPrime (logVertexIdeal x Y e N nY nE))]
    (hG : IsLogGerm (logDropRing x Y e N nY nE)
      (logDropFamily x Y e N nY nE (logVertexIdeal x Y e N nY nE)) p₀ (d + 2))
    [Nontrivial (logStratum D e)]
    [Nontrivial (logStratum (logDropRing x Y e N nY nE)
      (logDropFamily x Y e N nY nE (logVertexIdeal x Y e N nY nE)))] :
    ∃ π : logStratum D e →+* logStratum (logDropRing x Y e N nY nE)
        (logDropFamily x Y e N nY nE (logVertexIdeal x Y e N nY nE)),
      (∀ d' : D, π (logStratumMk D e d') = logStratumMk (logDropRing x Y e N nY nE)
        (logDropFamily x Y e N nY nE (logVertexIdeal x Y e N nY nE))
          (logDropMk x Y e N nY nE (algebraMap D _ d'))) ∧
      ∃ ε : ResidueField (logStratum D e) ≃+* ResidueField (logStratum (logDropRing x Y e N nY nE)
          (logDropFamily x Y e N nY nE (logVertexIdeal x Y e N nY nE))),
        ∀ z, ε (residue (logStratum D e) z) = residue _ (π z) := by
  exact logDropInvRes_residue x Y e N nY nE
    (fun i => hS.lift.1 ▸ Ideal.subset_span (Or.inl (Or.inl (Or.inl ⟨i, rfl⟩))))
    (fun j => hS.lift.1 ▸ Ideal.subset_span (Or.inl (Or.inl (Or.inr ⟨j, rfl⟩))))
    hS.germ.mem_maximalIdeal

theorem logDropInv_psi [IsNoetherianRing D] [Nontrivial (logStratum D e)] :
    ∃ ψ : logVertexAlgebra x Y e N nY nE →+* Descent.vertexAlgebraE
        (fun i => logStratumMk D e (x i)) (fun j => logStratumMk D e (Y j)) N nY,
      ψ (logVertexT x Y e N nY nE) = vertexT
        (fun i => algebraMap _ (Descent.Completion (logStratum D e)) (logStratumMk D e (x i)))
        (fun j => algebraMap _ (Descent.Completion (logStratum D e)) (logStratumMk D e (Y j))) N nY ∧
      (∀ i, ψ (logVertexX x Y e N nY nE i) = vertexX
        (fun i => algebraMap _ (Descent.Completion (logStratum D e)) (logStratumMk D e (x i)))
        (fun j => algebraMap _ (Descent.Completion (logStratum D e)) (logStratumMk D e (Y j))) N nY i) ∧
      (∀ j, ψ (logVertexY x Y e N nY nE j) = vertexY
        (fun i => algebraMap _ (Descent.Completion (logStratum D e)) (logStratumMk D e (x i)))
        (fun j => algebraMap _ (Descent.Completion (logStratum D e)) (logStratumMk D e (Y j))) N nY j) ∧
      (∀ j, ψ (logVertexE x Y e N nY nE j) = 0) ∧
      ∀ d' : D, ψ (algebraMap D _ d') = algebraMap (Descent.Completion (logStratum D e)) _
        (algebraMap (logStratum D e) _ (logStratumMk D e d')) := by
  exact logDropInvMaps_psi

theorem logDropInv_comap (hS : IsLogDropData (e := e) p₀ d g x Y u w N nY nE)
    [(logVertexIdeal x Y e N nY nE).IsPrime] [IsNoetherianRing D] [Nontrivial (logStratum D e)]
    {C : Type*} [CommRing C] [IsLocalRing C]
    (ψ : logVertexAlgebra x Y e N nY nE →+* Descent.vertexAlgebraE
        (fun i => logStratumMk D e (x i)) (fun j => logStratumMk D e (Y j)) N nY)
    (hψT : ψ (logVertexT x Y e N nY nE) = vertexT
        (fun i => algebraMap _ (Descent.Completion (logStratum D e)) (logStratumMk D e (x i)))
        (fun j => algebraMap _ (Descent.Completion (logStratum D e)) (logStratumMk D e (Y j))) N nY)
    (hψX : ∀ i, ψ (logVertexX x Y e N nY nE i) = vertexX
        (fun i => algebraMap _ (Descent.Completion (logStratum D e)) (logStratumMk D e (x i)))
        (fun j => algebraMap _ (Descent.Completion (logStratum D e)) (logStratumMk D e (Y j))) N nY i)
    (hψY : ∀ j, ψ (logVertexY x Y e N nY nE j) = vertexY
        (fun i => algebraMap _ (Descent.Completion (logStratum D e)) (logStratumMk D e (x i)))
        (fun j => algebraMap _ (Descent.Completion (logStratum D e)) (logStratumMk D e (Y j))) N nY j)
    (hψE : ∀ j, ψ (logVertexE x Y e N nY nE j) = 0)
    (hψD : ∀ d' : D, ψ (algebraMap D _ d') = algebraMap (Descent.Completion (logStratum D e)) _
        (algebraMap (logStratum D e) _ (logStratumMk D e d')))
    (h : Descent.vertexAlgebraE (fun i => logStratumMk D e (x i)) (fun j => logStratumMk D e (Y j))
      N nY →+* C)
    (hT : h (vertexT
        (fun i => algebraMap _ (Descent.Completion (logStratum D e)) (logStratumMk D e (x i)))
        (fun j => algebraMap _ (Descent.Completion (logStratum D e)) (logStratumMk D e (Y j))) N nY) = 0)
    (hY : ∀ j, h (vertexY
        (fun i => algebraMap _ (Descent.Completion (logStratum D e)) (logStratumMk D e (x i)))
        (fun j => algebraMap _ (Descent.Completion (logStratum D e)) (logStratumMk D e (Y j))) N nY j) ∈
      maximalIdeal C)
    (hu : ∀ k, h (algebraMap (Descent.Completion (logStratum D e)) _
        (algebraMap (logStratum D e) _ (logStratumMk D e (u k)))) ∈ maximalIdeal C) :
    (maximalIdeal C).comap (h.comp ψ) = logVertexIdeal x Y e N nY nE := by
  exact logDropInvMaps_comap hS ψ hψT hψX hψY hψE hψD h hT hY hu

theorem logDropInv_series_ext {σ k C : Type*} [Finite σ] [Field k] [CommRing C] [IsLocalRing C]
    [IsAdicComplete (maximalIdeal C) C] {A B : MvPowerSeries σ k →+* C}
    (hC : A.comp MvPowerSeries.C = B.comp MvPowerSeries.C)
    (hX : ∀ s, A (MvPowerSeries.X s) = B (MvPowerSeries.X s))
    (hm : ∀ s, A (MvPowerSeries.X s) ∈ maximalIdeal C) : A = B := by
  exact logDropInvMaps_series_ext hC hX hm

private def logDropInvCoeff {k k' : Type*} [Field k] [Field k'] (ε : k ≃+* k') (σ : Type*) :
    MvPowerSeries σ k ≃+* MvPowerSeries σ k' where
  toFun := MvPowerSeries.map (ε : k →+* k')
  invFun := MvPowerSeries.map (ε.symm : k' →+* k)
  left_inv F := by
    ext c
    simp [MvPowerSeries.coeff_map]
  right_inv F := by
    ext c
    simp [MvPowerSeries.coeff_map]
  map_mul' := map_mul _
  map_add' := map_add _

private abbrev logDropInvSo (x : Fin m → D) (Y : Fin a → D) (e : Fin s → D) (N : ℕ)
    (nY : Fin a → ℕ) (nE : Fin s → ℕ) [(logVertexIdeal x Y e N nY nE).IsPrime]
    [IsNoetherianRing (Localization.AtPrime (logVertexIdeal x Y e N nY nE))] : Type u :=
  logStratum (logDropRing x Y e N nY nE) (logDropFamily x Y e N nY nE (logVertexIdeal x Y e N nY nE))

private abbrev logDropInvMk (x : Fin m → D) (Y : Fin a → D) (e : Fin s → D) (N : ℕ)
    (nY : Fin a → ℕ) (nE : Fin s → ℕ) [(logVertexIdeal x Y e N nY nE).IsPrime]
    [IsNoetherianRing (Localization.AtPrime (logVertexIdeal x Y e N nY nE))] :
    logDropRing x Y e N nY nE →+* logDropInvSo x Y e N nY nE :=
  logStratumMk (logDropRing x Y e N nY nE) (logDropFamily x Y e N nY nE (logVertexIdeal x Y e N nY nE))

private theorem logDropInv_root_transfer {V Vo A : Type*} [CommRing V] [IsDomain V] [CommRing Vo]
    [IsDomain Vo] [CommRing A] (δ : V ≃+* Vo) (ι : A →+* V) (P : Polynomial V)
    (θ : AlgebraicClosure (FractionRing Vo))
    (hθ : (P.map ((algebraMap Vo (AlgebraicClosure (FractionRing Vo))).comp δ.toRingHom)).IsRoot θ)
    (Q : Polynomial A) (k : ℕ)
    (hk : P.map (algebraMap V (FractionRing V)) ∣ ((Q.map ι).map (algebraMap V (FractionRing V))) ^ k) :
    Polynomial.eval₂ ((algebraMap Vo (AlgebraicClosure (FractionRing Vo))).comp (δ.toRingHom.comp ι))
      θ Q = 0 := by
  set fδ := IsFractionRing.ringEquivOfRingEquiv (K := FractionRing V) (L := FractionRing Vo) δ with hfδ
  have hfa : ∀ g, fδ (algebraMap V (FractionRing V) g) = algebraMap Vo (FractionRing Vo) (δ g) :=
    fun g => IsFractionRing.ringEquivOfRingEquiv_algebraMap δ g
  have hk3 := Polynomial.map_dvd ((algebraMap (FractionRing Vo) (AlgebraicClosure (FractionRing Vo))).comp
    fδ.toRingHom) hk
  have e1 : (P.map (algebraMap V (FractionRing V))).map
      ((algebraMap (FractionRing Vo) (AlgebraicClosure (FractionRing Vo))).comp fδ.toRingHom) =
      P.map ((algebraMap Vo (AlgebraicClosure (FractionRing Vo))).comp δ.toRingHom) := by
    rw [Polynomial.map_map]
    congr 1
    refine RingHom.ext fun g => ?_
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, hfa]
    exact (IsScalarTower.algebraMap_apply Vo (FractionRing Vo) _ (δ g)).symm
  have e2 : (((Q.map ι).map (algebraMap V (FractionRing V))) ^ k).map
      ((algebraMap (FractionRing Vo) (AlgebraicClosure (FractionRing Vo))).comp fδ.toRingHom) =
      (Q.map ((algebraMap Vo (AlgebraicClosure (FractionRing Vo))).comp (δ.toRingHom.comp ι))) ^ k := by
    rw [Polynomial.map_pow, Polynomial.map_map, Polynomial.map_map]
    congr 2
    refine RingHom.ext fun g => ?_
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, hfa]
    exact (IsScalarTower.algebraMap_apply Vo (FractionRing Vo) _ (δ (ι g))).symm
  rw [e1, e2] at hk3
  have h4 := hθ.dvd hk3
  rw [Polynomial.IsRoot, Polynomial.eval_pow, Polynomial.eval_map] at h4
  exact (pow_eq_zero_iff'.mp h4).1

private theorem logDropInv_X_mem {σ k : Type*} [Field k] (s : σ) :
    (MvPowerSeries.X s : MvPowerSeries σ k) ∈ maximalIdeal (MvPowerSeries σ k) := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, MvPowerSeries.isUnit_iff_constantCoeff]
  simp

open scoped TensorProduct in

private theorem logDropInv_exists_complete {A B V Ω : Type u} [CommRing A] [CommRing B] [CommRing V]
    [Field Ω] [IsLocalRing V] [IsNoetherianRing V] [IsAdicComplete (maximalIdeal V) V]
    [Algebra A B] [Module.Finite A B] (ιV : A →+* V) (σ : B →+* Ω) (j : V →+* Ω)
    (hσj : σ.comp (algebraMap A B) = j.comp ιV) :
    ∃ (C : Type u) (_ : CommRing C) (_ : IsLocalRing C), IsNoetherianRing C ∧
      IsAdicComplete (maximalIdeal C) C ∧
      ∃ (bC : B →+* C) (vC : V →+* C) (τ : C →+* Ω),
        bC.comp (algebraMap A B) = vC.comp ιV ∧ τ.comp bC = σ ∧ τ.comp vC = j ∧
        ∀ v ∈ maximalIdeal V, vC v ∈ maximalIdeal C := by
  let _ : Algebra A V := ιV.toAlgebra
  let _ : Algebra A Ω := (j.comp ιV).toAlgebra
  let σA : B →ₐ[A] Ω := { toRingHom := σ, commutes' := fun r => RingHom.congr_fun hσj r }
  let jA : V →ₐ[A] Ω := { toRingHom := j, commutes' := fun r => rfl }
  let σ₀ : TensorProduct A V B →ₐ[A] Ω := Algebra.TensorProduct.productMap jA σA
  obtain ⟨n, hn, hker⟩ := Ideal.exists_le_maximal (RingHom.ker σ₀.toRingHom)
    (RingHom.ker_ne_top σ₀.toRingHom)
  let C := Localization.AtPrime n
  have hC : IsAdicComplete (maximalIdeal C) C :=
    finiteAlgebra_localization_isAdicComplete (V := V) (E := TensorProduct A V B) ⟨n, hn⟩
  have hunit : ∀ y : n.primeCompl, IsUnit (σ₀.toRingHom y) := by
    intro y
    refine isUnit_iff_ne_zero.mpr fun h0 => y.2 (hker ?_)
    exact h0
  let τ : C →+* Ω := IsLocalization.lift (M := n.primeCompl) (S := C) hunit
  let c₀ : TensorProduct A V B →+* C := algebraMap (TensorProduct A V B) (Localization.AtPrime n)
  have hfinC : Module.Finite V C := finiteAlgebra_localization_finite (V := V)
    (E := TensorProduct A V B) ⟨n, hn⟩
  have hnC : IsNoetherianRing C := isNoetherian_of_tower V inferInstance
  refine ⟨C, inferInstance, inferInstance, hnC, hC, c₀.comp Algebra.TensorProduct.includeRight.toRingHom,
    c₀.comp Algebra.TensorProduct.includeLeftRingHom, τ, ?_, ?_, ?_, ?_⟩
  · refine RingHom.ext fun r => ?_
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.includeLeftRingHom_apply]
    congr 1
    rw [Algebra.algebraMap_eq_smul_one, ← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
    rfl
  · refine RingHom.ext fun b => ?_
    show τ (c₀ (1 ⊗ₜ b)) = σ b
    rw [IsLocalization.lift_eq]
    show σ₀ (1 ⊗ₜ b) = σ b
    rw [Algebra.TensorProduct.productMap_apply_tmul, map_one, one_mul]
    rfl
  · refine RingHom.ext fun v => ?_
    show τ (c₀ (v ⊗ₜ 1)) = j v
    rw [IsLocalization.lift_eq]
    show σ₀ (v ⊗ₜ 1) = j v
    rw [Algebra.TensorProduct.productMap_apply_tmul, map_one, mul_one]
    rfl
  · intro v hv
    have hmax := Ideal.isMaximal_under_of_isIntegral_of_isMaximal (R := V) (maximalIdeal C)
    have heq := IsLocalRing.eq_maximalIdeal hmax
    have : v ∈ (maximalIdeal C).under V := heq ▸ hv
    exact this

private theorem logDropInv_point {R C Ω k : Type u} {σ : Type*} [Fintype σ] [Field k] [CommRing R]
    [CommRing C] [IsLocalRing C] [IsNoetherianRing C] (hCc : IsAdicComplete (maximalIdeal C) C)
    [Field Ω] (I : Ideal R) (F : R →+* C) (hF : ∀ z ∈ I, F z = 0)
    (Φo : MvPowerSeries σ k →+* R ⧸ I.radical) (vC : MvPowerSeries σ k →+* C) (τ : C →+* Ω)
    (hC : ∀ c : k, ∃ z : R, Φo (MvPowerSeries.C c) = Ideal.Quotient.mk _ z ∧
      F z = vC (MvPowerSeries.C c))
    (hX : ∀ s, ∃ z : R, Φo (MvPowerSeries.X s) = Ideal.Quotient.mk _ z ∧
      F z = vC (MvPowerSeries.X s))
    (hm : ∀ s, vC (MvPowerSeries.X s) ∈ maximalIdeal C) :
    ∃ τo : R ⧸ I.radical →+* Ω, τo.comp Φo = τ.comp vC ∧
      ∀ z, τo (Ideal.Quotient.mk _ z) = τ (F z) := by
  have hnil : nilradical C ≠ ⊤ := by
    intro h
    have h1 : (1 : C) ∈ nilradical C := h ▸ Submodule.mem_top
    obtain ⟨k, hk⟩ := h1
    rw [one_pow] at hk
    exact one_ne_zero hk
  let _ := sepFinite_quotient_isLocalRing (nilradical C) hnil
  have := hCc
  have hCr := sepFinite_quotient_isAdicComplete (nilradical C) hnil
  let Fb : R ⧸ I.radical →+* C ⧸ nilradical C :=
    Ideal.Quotient.lift _ ((Ideal.Quotient.mk (nilradical C)).comp F) (fun z hz => by
      obtain ⟨n, hn⟩ := hz
      rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
      exact ⟨n, by rw [← map_pow]; exact hF _ hn⟩)
  let τr : C ⧸ nilradical C →+* Ω := Ideal.Quotient.lift _ τ (fun z hz => by
    obtain ⟨n, hn⟩ := hz
    have : τ z ^ n = 0 := by rw [← map_pow, hn, map_zero]
    exact pow_eq_zero_iff'.mp this |>.1)
  have hFb : ∀ z, Fb (Ideal.Quotient.mk _ z) = Ideal.Quotient.mk _ (F z) := fun z => rfl
  have hAB : Fb.comp Φo = (Ideal.Quotient.mk (nilradical C)).comp vC := by
    have := hCr
    refine logDropInv_series_ext ?_ (fun s => ?_) (fun s => ?_)
    · refine RingHom.ext fun c => ?_
      obtain ⟨z, hz, hFz⟩ := hC c
      simp only [RingHom.comp_apply, hz, hFb, hFz]
    · obtain ⟨z, hz, hFz⟩ := hX s
      simp only [RingHom.comp_apply, hz, hFb, hFz]
    · obtain ⟨z, hz, hFz⟩ := hX s
      simp only [RingHom.comp_apply, hz, hFb, hFz]
      exact IsLocalRing.map_maximalIdeal_le (Ideal.Quotient.mk (nilradical C))
        (Ideal.mem_map_of_mem _ (hm s))
  refine ⟨τr.comp Fb, ?_, fun z => rfl⟩
  rw [RingHom.comp_assoc, hAB, ← RingHom.comp_assoc]
  rfl

set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 800000 in
private theorem logDropInv_roots (hS : IsLogDropData (e := e) p₀ d g x Y u w N nY nE)
    [(logVertexIdeal x Y e N nY nE).IsPrime]
    [IsNoetherianRing (Localization.AtPrime (logVertexIdeal x Y e N nY nE))]
    [Nontrivial (logStratum D e)] [Nontrivial (logDropInvSo x Y e N nY nE)]
    (hDDS : IsClassDD (logStratum D e))
    {ιS : ResidueField (logStratum D e) →+* logStratum D e}
    {ΦS : MvPowerSeries (Fin (a + f)) (ResidueField (logStratum D e)) →+* logStratum D e}
    {F₀ : MonicSystem (MvPowerSeries (Fin (a + f)) (ResidueField (logStratum D e))) (Fin m)}
    (hΦSC : ΦS.comp MvPowerSeries.C = ιS)
    (hΦSX : ∀ k, ΦS (MvPowerSeries.X k) = Fin.append (fun j => logStratumMk D e (Y j))
      (fun i => logStratumMk D e (u i)) k)
    (hΦS : IsProjection (logStratum D e) ΦS)
    (hsurjS : Function.Surjective (MvPolynomial.eval₂Hom ΦS fun i => logStratumMk D e (x i)))
    (hF₀ : IsCharacteristicSystem (logStratum D e) ΦS (fun i => logStratumMk D e (x i)) F₀)
    (hadmS : F₀.Admissible 0 (Centre.standard (Fin.append (fun j => (w j : ℝ))
      (fun _ : Fin f => (0 : ℝ))) (logStratumInv_weights_nonneg hS.lift.2.2.1)))
    (πSo : logStratum D e →+* logDropInvSo x Y e N nY nE)
    (hπ : ∀ d' : D, πSo (logStratumMk D e d') =
      logDropInvMk x Y e N nY nE (logDropMk x Y e N nY nE (algebraMap D _ d')))
    (ε : ResidueField (logStratum D e) ≃+* ResidueField (logDropInvSo x Y e N nY nE))
    {ιo : ResidueField (logDropInvSo x Y e N nY nE) →+* logDropInvSo x Y e N nY nE}
    (hιo : ∀ c, ιo (ε c) = πSo (ιS c))
    {Φo : MvPowerSeries (Fin (a + f)) (ResidueField (logDropInvSo x Y e N nY nE)) →+*
      logDropInvSo x Y e N nY nE}
    (hΦoC : Φo.comp MvPowerSeries.C = ιo)
    (hΦoX : ∀ k, Φo (MvPowerSeries.X k) =
      Fin.append (fun j => logDropInvMk x Y e N nY nE (logDropY x Y e N nY nE j))
        (fun i => logDropInvMk x Y e N nY nE (logDropU x Y e N nY nE u i)) k)
    (hΦo : IsProjection (logDropInvSo x Y e N nY nE) Φo)
    {Go : MonicSystem (MvPowerSeries (Fin (a + f)) (ResidueField (logDropInvSo x Y e N nY nE))) (Fin m)}
    (hGo : IsCharacteristicSystem (logDropInvSo x Y e N nY nE) Φo
      (fun i => logDropInvMk x Y e N nY nE (logDropX x Y e N nY nE i)) Go)
    (i : Fin m)
    (θ : AlgebraicClosure (FractionRing (MvPowerSeries (Fin (a + f))
      (ResidueField (logDropInvSo x Y e N nY nE)))))
    (hθ : θ ∈ ((((F₀.initialSystem (Fin.append (fun j => (w j : ℝ)) (fun _ : Fin f => (0 : ℝ)))).map
      (logDropInvCoeff ε (Fin (a + f))).toRingHom).f i).map (algebraMap _
        (AlgebraicClosure (FractionRing (MvPowerSeries (Fin (a + f))
          (ResidueField (logDropInvSo x Y e N nY nE))))))).roots) :
    ((Go.f i).map (algebraMap _ (AlgebraicClosure (FractionRing (MvPowerSeries (Fin (a + f))
      (ResidueField (logDropInvSo x Y e N nY nE))))))).IsRoot θ := by

  classical
  have hD := hS.germ
  have : IsNoetherianRing D := hD.isNoetherianRing
  have hc : IsAdicComplete (maximalIdeal (logStratum D e)) (logStratum D e) :=
    logStratumInv_isAdicComplete hD
  have hNpos : 0 < N := hS.N_pos
  have hNq : (0 : ℚ) < N := by exact_mod_cast hNpos
  have hnY : ∀ j, 0 < nY j := fun j => by
    have h := (hS.lift.2.2.1 j).1
    rw [hS.w_eq j] at h
    exact_mod_cast (div_pos_iff_of_pos_right hNq).mp h

  set E := coneStratumL7CompEquiv hc with hE
  set σe : Fin (a + f) ≃ Fin a ⊕ Fin f := finSumFinEquiv.symm with hσe
  set rn := (MvPowerSeries.renameEquiv (ResidueField (Descent.Completion (logStratum D e)))
    σe).toRingEquiv with hrn
  set β := (coneStratumL7Coeff E (Fin (a + f))).trans rn with hβ
  set φ₁ := E.toRingHom.comp (ΦS.comp (coneStratumL7Coeff E (Fin (a + f))).symm.toRingHom)
    with hφ₁
  set φh := φ₁.comp rn.symm.toRingHom with hφh
  have hφ₁p := coneStratumL7_isProjection E hΦS
  have hφhp : IsProjection _ φh :=
    LocalInvariant.admissibleFacts_isProjection_comp hφ₁p rn.symm fun c => by
      simp [hrn, MvPowerSeries.renameEquiv_symm]
  have hβφ : ∀ g, φh (β g) = E (ΦS g) := fun g => by
    simp [hφh, hφ₁, hβ]
  have hβX : ∀ v, β (MvPowerSeries.X v) = MvPowerSeries.X (σe v) := fun v => by
    simp [hβ, hrn, coneStratumL7Coeff, MvPowerSeries.renameEquiv]
  have hYh : ∀ j, φh (MvPowerSeries.X (Sum.inl j)) = algebraMap _
      (Descent.Completion (logStratum D e)) (logStratumMk D e (Y j)) := fun j => by
    rw [show (MvPowerSeries.X (Sum.inl j) : MvPowerSeries (Fin a ⊕ Fin f) _) =
      β (MvPowerSeries.X (Fin.castAdd f j)) by rw [hβX]; simp [hσe], hβφ, hΦSX, Fin.append_left]
    rfl
  have huh : ∀ t, φh (MvPowerSeries.X (Sum.inr t)) = algebraMap _
      (Descent.Completion (logStratum D e)) (logStratumMk D e (u t)) := fun t => by
    rw [show (MvPowerSeries.X (Sum.inr t) : MvPowerSeries (Fin a ⊕ Fin f) _) =
      β (MvPowerSeries.X (Fin.natAdd a t)) by rw [hβX]; simp [hσe], hβφ, hΦSX, Fin.append_right]
    rfl
  have htf := LocalInvariant.admissibleParameters_isTorsionFreeVia hDDS hΦS
  have htfh : IsTorsionFreeVia _ φh := by
    intro v d' hvd
    have h1 : φh v * d' = E (ΦS (β.symm v) * E.symm d') := by
      rw [map_mul, ← hβφ, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
    rw [h1, map_eq_zero_iff E E.injective] at hvd
    rcases htf _ _ hvd with h | h
    · left
      simpa using congrArg β h
    · right
      simpa using congrArg E h
  have hsurjh : Function.Surjective (MvPolynomial.eval₂Hom φh fun i =>
      algebraMap (logStratum D e) (Descent.Completion (logStratum D e))
        (logStratumMk D e (x i))) := by
    intro z
    obtain ⟨q, hq⟩ := hsurjS (E.symm z)
    refine ⟨MvPolynomial.map β.toRingHom q, ?_⟩
    rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_map]
    have h2 : φh.comp β.toRingHom = E.toRingHom.comp ΦS := RingHom.ext fun g => hβφ g
    rw [h2]
    have h3 := congrArg E hq
    rw [RingEquiv.apply_symm_apply, MvPolynomial.coe_eval₂Hom] at h3
    rw [← h3]
    exact (MvPolynomial.eval₂_comp_left E.toRingHom ΦS _ q).symm
  have hβc : β.toRingHom = rn.toRingHom.comp (coneStratumL7Coeff E (Fin (a + f))).toRingHom := rfl
  have hcharh : IsCharacteristicSystem (Descent.Completion (logStratum D e)) φh
      (fun i => algebraMap (logStratum D e) (Descent.Completion (logStratum D e))
        (logStratumMk D e (x i))) (F₀.map β.toRingHom) := by
    have h1 := coneStratumL7_isCharSystem E hΦS hF₀
    have h2 := LocalInvariant.admissibleFacts_projectionCharpoly_comp hφ₁p rn fun c => by
      simp [hrn, MvPowerSeries.renameEquiv_symm]
    rw [hβc, ← MonicSystem.map_map]
    refine ⟨?_, fun i => ?_⟩
    · rw [MonicSystem.map_deg, h1.deg_eq]
      exact h2.1.symm
    · exact h2.2 _ _ (h1.map_eq i)
  have hw' : ∀ t, 0 ≤ (Fin.append (fun j => (w j : ℝ)) (fun _ : Fin f => (0 : ℝ)) ∘ σe.symm) t :=
    fun t => logStratumInv_weights_nonneg hS.lift.2.2.1 _
  have hwe : Fin.append (fun j => (w j : ℝ)) (fun _ : Fin f => (0 : ℝ)) ∘ σe.symm =
      Descent.vertexWeightZero (f := f) nY N := by
    funext v
    rcases v with j | t
    · simp [hσe, Descent.vertexWeightZero, hS.w_eq j]
    · simp [hσe, Descent.vertexWeightZero]
  have hadmh : (F₀.map β.toRingHom).Admissible 0 (Centre.standard
      (Descent.vertexWeightZero (f := f) nY N) (Descent.vertexWeightZero_nonneg nY N)) := by
    have h := coneStratumL7_admissible_map β.toRingHom σe (fun v => hβX v) _
      (logStratumInv_weights_nonneg hS.lift.2.2.1) hw' hadmS
    have hC : Centre.standard (k := ResidueField (Descent.Completion (logStratum D e)))
        (Fin.append (fun j => (w j : ℝ)) (fun _ : Fin f => (0 : ℝ)) ∘ σe.symm) hw' =
        Centre.standard (Descent.vertexWeightZero nY N) (Descent.vertexWeightZero_nonneg nY N) := by
      congr 1
    rwa [hC] at h
  obtain ⟨ι, hιinj, hιY, hιg, hdvd⟩ := coneStratum_vertex_initial_dvd
    (fun i => logStratumMk D e (x i)) (fun j => logStratumMk D e (Y j))
    (fun t => logStratumMk D e (u t)) N nY φh hφhp htfh hYh huh hsurjh
    (F₀.map β.toRingHom) hcharh hadmh hNpos hnY

  letI algRE := (Descent.vertexRToE (fun i => logStratumMk D e (x i))
    (fun j => logStratumMk D e (Y j)) N nY φh hYh).toAlgebra
  set γo := logDropInvCoeff ε (Fin (a + f)) with hγo
  set δ : MvPowerSeries (Fin a ⊕ Fin f) (ResidueField (Descent.Completion (logStratum D e))) ≃+*
      MvPowerSeries (Fin (a + f)) (ResidueField (logDropInvSo x Y e N nY nE)) :=
    β.symm.trans γo with hδ
  have hδβ : δ.toRingHom.comp β.toRingHom = γo.toRingHom := RingHom.ext fun g => by
    simp [hδ]
  set ρ := (algebraMap (MvPowerSeries (Fin (a + f)) (ResidueField (logDropInvSo x Y e N nY nE)))
    (AlgebraicClosure (FractionRing (MvPowerSeries (Fin (a + f))
      (ResidueField (logDropInvSo x Y e N nY nE)))))).comp (δ.toRingHom.comp ι) with hρ

  have hinit : ((F₀.map β.toRingHom).initialSystem (Descent.vertexWeightZero nY N)).f i =
      ((F₀.initialSystem (Fin.append (fun j => (w j : ℝ)) (fun _ : Fin f => (0 : ℝ)))).f i).map
        β.toRingHom := by
    have h1 := MonicSystem.transport_initialSystem_map F₀
      (ResidueField.mapEquiv E : ResidueField (logStratum D e) →+*
        ResidueField (Descent.Completion (logStratum D e)))
      (Fin.append (fun j => (w j : ℝ)) (fun _ : Fin f => (0 : ℝ)))
    have h2 := MonicSystem.scaling_initialSystem_map_rename
      (F₀.map (MvPowerSeries.map (ResidueField.mapEquiv E : ResidueField (logStratum D e) →+*
        ResidueField (Descent.Completion (logStratum D e))))) σe
      (Fin.append (fun j => (w j : ℝ)) (fun _ : Fin f => (0 : ℝ)))
    rw [hwe, ← hrn] at h2
    have hc' : (coneStratumL7Coeff E (Fin (a + f))).toRingHom =
        MvPowerSeries.map (ResidueField.mapEquiv E : ResidueField (logStratum D e) →+*
          ResidueField (Descent.Completion (logStratum D e))) := rfl
    have hsys : (F₀.map β.toRingHom).initialSystem (Descent.vertexWeightZero nY N) =
        (F₀.initialSystem (Fin.append (fun j => (w j : ℝ)) (fun _ : Fin f => (0 : ℝ)))).map
          β.toRingHom := by
      rw [hβc, ← MonicSystem.map_map, ← MonicSystem.map_map, hc', h1, ← h2]
    rw [hsys]
    rfl

  have hQroot : ∀ Q : Polynomial (LargeCharacteristic.weightedReesRing (ResidueField (Descent.Completion (logStratum D e))) (Fin f) nY ⧸
        Ideal.span {LargeCharacteristic.weightedReesT (ResidueField (Descent.Completion (logStratum D e))) (Fin f) nY}),
      IsNilpotent (Polynomial.aeval (Ideal.Quotient.mk ((Ideal.span {(LargeCharacteristic.weightedReesT
        (ResidueField (Descent.Completion (logStratum D e))) (Fin f) nY)}).map
          (algebraMap (LargeCharacteristic.weightedReesRing (ResidueField (Descent.Completion
            (logStratum D e))) (Fin f) nY) (Descent.vertexAlgebraE (fun i => logStratumMk D e (x i))
              (fun j => logStratumMk D e (Y j)) N nY))) (vertexX (fun i => algebraMap _ (Descent.Completion (logStratum D e)) (logStratumMk D e (x i)))
        (fun j => algebraMap _ (Descent.Completion (logStratum D e)) (logStratumMk D e (Y j))) N nY i)) Q) →
      Polynomial.eval₂ ρ θ Q = 0 := by
    intro Q hnil
    obtain ⟨k, hk⟩ := hdvd i Q hnil
    rw [hinit] at hk
    refine logDropInv_root_transfer δ ι _ θ ?_ Q k hk
    simp only [MonicSystem.map_f] at hθ
    have hθ' := Polynomial.isRoot_of_mem_roots hθ
    rw [Polynomial.map_map, RingHom.comp_assoc, hδβ]
    rwa [Polynomial.map_map] at hθ'

  have hfinE : Module.Finite (LargeCharacteristic.weightedReesRing (ResidueField (Descent.Completion (logStratum D e))) (Fin f) nY) (Descent.vertexAlgebraE (fun i => logStratumMk D e (x i)) (fun j => logStratumMk D e (Y j)) N nY) :=
    Descent.vertexRees_finite (fun i => logStratumMk D e (x i)) (fun j => logStratumMk D e (Y j))
      (fun t => logStratumMk D e (u t)) N nY φh hφhp htfh hYh huh hsurjh (F₀.map β.toRingHom)
      hcharh hadmh hNpos hnY
  have hfinR : Module.Finite (LargeCharacteristic.weightedReesRing (ResidueField (Descent.Completion (logStratum D e))) (Fin f) nY) ((Descent.vertexAlgebraE (fun i => logStratumMk D e (x i)) (fun j => logStratumMk D e (Y j)) N nY) ⧸ ((Ideal.span {LargeCharacteristic.weightedReesT (ResidueField (Descent.Completion (logStratum D e))) (Fin f) nY}).map (algebraMap (LargeCharacteristic.weightedReesRing (ResidueField (Descent.Completion (logStratum D e))) (Fin f) nY) (Descent.vertexAlgebraE (fun i => logStratumMk D e (x i)) (fun j => logStratumMk D e (Y j)) N nY)))) :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ (LargeCharacteristic.weightedReesRing (ResidueField (Descent.Completion (logStratum D e))) (Fin f) nY) ((Ideal.span {LargeCharacteristic.weightedReesT (ResidueField (Descent.Completion (logStratum D e))) (Fin f) nY}).map (algebraMap (LargeCharacteristic.weightedReesRing (ResidueField (Descent.Completion (logStratum D e))) (Fin f) nY) (Descent.vertexAlgebraE (fun i => logStratumMk D e (x i)) (fun j => logStratumMk D e (Y j)) N nY)))).toLinearMap
      Ideal.Quotient.mk_surjective
  have hfinRT : Module.Finite (LargeCharacteristic.weightedReesRing (ResidueField (Descent.Completion (logStratum D e))) (Fin f) nY ⧸
        Ideal.span {LargeCharacteristic.weightedReesT (ResidueField (Descent.Completion (logStratum D e))) (Fin f) nY}) (Descent.vertexAlgebraE (fun i => logStratumMk D e (x i)) (fun j => logStratumMk D e (Y j)) N nY ⧸
        (Ideal.span {LargeCharacteristic.weightedReesT (ResidueField (Descent.Completion (logStratum D e))) (Fin f) nY}).map
          (algebraMap (LargeCharacteristic.weightedReesRing (ResidueField (Descent.Completion (logStratum D e))) (Fin f) nY)
            (Descent.vertexAlgebraE (fun i => logStratumMk D e (x i)) (fun j => logStratumMk D e (Y j)) N nY))) :=
    Module.Finite.of_restrictScalars_finite (LargeCharacteristic.weightedReesRing (ResidueField (Descent.Completion (logStratum D e))) (Fin f) nY) _ _
  have : Algebra.IsIntegral (LargeCharacteristic.weightedReesRing (ResidueField (Descent.Completion (logStratum D e))) (Fin f) nY ⧸
        Ideal.span {LargeCharacteristic.weightedReesT (ResidueField (Descent.Completion (logStratum D e))) (Fin f) nY}) (Descent.vertexAlgebraE (fun i => logStratumMk D e (x i)) (fun j => logStratumMk D e (Y j)) N nY ⧸
        (Ideal.span {LargeCharacteristic.weightedReesT (ResidueField (Descent.Completion (logStratum D e))) (Fin f) nY}).map
          (algebraMap (LargeCharacteristic.weightedReesRing (ResidueField (Descent.Completion (logStratum D e))) (Fin f) nY)
            (Descent.vertexAlgebraE (fun i => logStratumMk D e (x i)) (fun j => logStratumMk D e (Y j)) N nY))) := Algebra.IsIntegral.of_finite _ _
  obtain ⟨σ, hσA, hσx⟩ := dropStratum_exists_extension (A := (LargeCharacteristic.weightedReesRing (ResidueField (Descent.Completion (logStratum D e))) (Fin f) nY ⧸
        Ideal.span {LargeCharacteristic.weightedReesT (ResidueField (Descent.Completion (logStratum D e))) (Fin f) nY})) (B := (Descent.vertexAlgebraE (fun i => logStratumMk D e (x i)) (fun j => logStratumMk D e (Y j)) N nY ⧸
        (Ideal.span {LargeCharacteristic.weightedReesT (ResidueField (Descent.Completion (logStratum D e))) (Fin f) nY}).map
          (algebraMap (LargeCharacteristic.weightedReesRing (ResidueField (Descent.Completion (logStratum D e))) (Fin f) nY)
            (Descent.vertexAlgebraE (fun i => logStratumMk D e (x i)) (fun j => logStratumMk D e (Y j)) N nY)))) ρ
    (Ideal.Quotient.mk ((Ideal.span {LargeCharacteristic.weightedReesT (ResidueField (Descent.Completion (logStratum D e))) (Fin f) nY}).map (algebraMap (LargeCharacteristic.weightedReesRing (ResidueField (Descent.Completion (logStratum D e))) (Fin f) nY) (Descent.vertexAlgebraE (fun i => logStratumMk D e (x i)) (fun j => logStratumMk D e (Y j)) N nY))) (vertexX (fun i => algebraMap _ (Descent.Completion (logStratum D e)) (logStratumMk D e (x i)))
        (fun j => algebraMap _ (Descent.Completion (logStratum D e)) (logStratumMk D e (Y j))) N nY i)) θ hQroot

  obtain ⟨C, _, _, hnC, hCc, bC, vC, τ, hbv, hτb, hτv, hvm⟩ :=
    logDropInv_exists_complete (A := (LargeCharacteristic.weightedReesRing (ResidueField (Descent.Completion (logStratum D e))) (Fin f) nY ⧸
        Ideal.span {LargeCharacteristic.weightedReesT (ResidueField (Descent.Completion (logStratum D e))) (Fin f) nY})) (B := (Descent.vertexAlgebraE (fun i => logStratumMk D e (x i)) (fun j => logStratumMk D e (Y j)) N nY ⧸
        (Ideal.span {LargeCharacteristic.weightedReesT (ResidueField (Descent.Completion (logStratum D e))) (Fin f) nY}).map
          (algebraMap (LargeCharacteristic.weightedReesRing (ResidueField (Descent.Completion (logStratum D e))) (Fin f) nY)
            (Descent.vertexAlgebraE (fun i => logStratumMk D e (x i)) (fun j => logStratumMk D e (Y j)) N nY)))) (V := (MvPowerSeries (Fin (a + f)) (ResidueField (logDropInvSo x Y e N nY nE)))) (Ω := (AlgebraicClosure (FractionRing (MvPowerSeries (Fin (a + f)) (ResidueField (logDropInvSo x Y e N nY nE))))))
      (δ.toRingHom.comp ι) σ (algebraMap _ _) hσA
  have hbvx : ∀ r, bC (algebraMap (LargeCharacteristic.weightedReesRing (ResidueField (Descent.Completion (logStratum D e))) (Fin f) nY ⧸
        Ideal.span {LargeCharacteristic.weightedReesT (ResidueField (Descent.Completion (logStratum D e))) (Fin f) nY}) (Descent.vertexAlgebraE (fun i => logStratumMk D e (x i)) (fun j => logStratumMk D e (Y j)) N nY ⧸
        (Ideal.span {LargeCharacteristic.weightedReesT (ResidueField (Descent.Completion (logStratum D e))) (Fin f) nY}).map
          (algebraMap (LargeCharacteristic.weightedReesRing (ResidueField (Descent.Completion (logStratum D e))) (Fin f) nY)
            (Descent.vertexAlgebraE (fun i => logStratumMk D e (x i)) (fun j => logStratumMk D e (Y j)) N nY))) r) = vC (δ (ι r)) := fun r =>
    RingHom.congr_fun hbv r

  obtain ⟨ψ, hψT, hψX, hψY, hψE, hψD⟩ := logDropInv_psi (x := x) (Y := Y) (e := e) (N := N)
    (nY := nY) (nE := nE)
  set h : (Descent.vertexAlgebraE (fun i => logStratumMk D e (x i)) (fun j => logStratumMk D e (Y j)) N nY) →+* C := bC.comp (Ideal.Quotient.mk ((Ideal.span {LargeCharacteristic.weightedReesT (ResidueField (Descent.Completion (logStratum D e))) (Fin f) nY}).map (algebraMap (LargeCharacteristic.weightedReesRing (ResidueField (Descent.Completion (logStratum D e))) (Fin f) nY) (Descent.vertexAlgebraE (fun i => logStratumMk D e (x i)) (fun j => logStratumMk D e (Y j)) N nY)))) with hh
  have hRE : ∀ r : (LargeCharacteristic.weightedReesRing (ResidueField (Descent.Completion (logStratum D e))) (Fin f) nY), h (algebraMap (LargeCharacteristic.weightedReesRing (ResidueField (Descent.Completion (logStratum D e))) (Fin f) nY) (Descent.vertexAlgebraE (fun i => logStratumMk D e (x i)) (fun j => logStratumMk D e (Y j)) N nY) r) = vC (δ (ι (Ideal.Quotient.mk _ r))) := by
    intro r
    rw [hh, RingHom.comp_apply, ← hbvx]
    rfl
  have hδX : ∀ v, δ (MvPowerSeries.X v) = MvPowerSeries.X (σe.symm v) := by
    intro v
    have h1 : β.symm (MvPowerSeries.X v) = MvPowerSeries.X (σe.symm v) := by
      rw [RingEquiv.symm_apply_eq, hβX, Equiv.apply_symm_apply]
    simp only [hδ, RingEquiv.trans_apply, h1]
    simp [hγo, logDropInvCoeff]
  have hT : h (vertexT (fun i => algebraMap _ (Descent.Completion (logStratum D e)) (logStratumMk D e (x i)))
      (fun j => algebraMap _ (Descent.Completion (logStratum D e)) (logStratumMk D e (Y j))) N nY) = 0 := by
    rw [← coneStratumL7_vertexRToE_T φh hYh, hh, RingHom.comp_apply]
    rw [show (Ideal.Quotient.mk ((Ideal.span {LargeCharacteristic.weightedReesT (ResidueField (Descent.Completion (logStratum D e))) (Fin f) nY}).map (algebraMap (LargeCharacteristic.weightedReesRing (ResidueField (Descent.Completion (logStratum D e))) (Fin f) nY) (Descent.vertexAlgebraE (fun i => logStratumMk D e (x i)) (fun j => logStratumMk D e (Y j)) N nY)))) (Descent.vertexRToE _ _ N nY φh hYh
        (LargeCharacteristic.weightedReesT (ResidueField (Descent.Completion (logStratum D e))) (Fin f) nY)) = 0 from
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ (Ideal.subset_span rfl)), map_zero]
  have hYv : ∀ j, h (vertexY (fun i => algebraMap _ (Descent.Completion (logStratum D e)) (logStratumMk D e (x i)))
      (fun j => algebraMap _ (Descent.Completion (logStratum D e)) (logStratumMk D e (Y j))) N nY j) =
      vC (MvPowerSeries.X (Fin.castAdd f j)) := by
    intro j
    rw [← coneStratumL7_vertexRToE_Y φh hYh]
    refine (hRE _).trans ?_
    rw [hιY, hδX]
    rfl
  have hUv : ∀ t, h (algebraMap (Descent.Completion (logStratum D e)) (Descent.vertexAlgebraE (fun i => logStratumMk D e (x i)) (fun j => logStratumMk D e (Y j)) N nY)
      (algebraMap (logStratum D e) _ (logStratumMk D e (u t)))) = vC (MvPowerSeries.X (Fin.natAdd a t)) := by
    intro t
    rw [← huh, ← coneStratumL7_vertexRToE_C φh hYh]
    refine (hRE _).trans ?_
    have hX : (MvPowerSeries.X (Sum.inr t) : MvPowerSeries (Fin a ⊕ Fin f)
        (ResidueField (Descent.Completion (logStratum D e)))) = MvPowerSeries.rename
          (⇑(Function.Embedding.inr : Fin f ↪ Fin a ⊕ Fin f)) (MvPowerSeries.X t) := by
      rw [MvPowerSeries.rename_X]
      rfl
    rw [hX, hιg, ← hX, hδX]
    rfl
  have hcomap := logDropInv_comap hS ψ hψT hψX hψY hψE hψD h hT
    (fun j => by rw [hYv]; exact hvm _ (logDropInv_X_mem _))
    (fun t => by rw [hUv]; exact hvm _ (logDropInv_X_mem _))
  obtain ⟨F, hF⟩ := dropStratum_completion_lift hCc (logVertexIdeal x Y e N nY nE) (h.comp ψ) hcomap

  have hFm : ∀ b, F (logDropMk x Y e N nY nE b) = h (ψ b) := fun b => hF b
  have hιSC : ∀ c'', ιS c'' = ΦS (MvPowerSeries.C c'') := fun c'' => (RingHom.congr_fun hΦSC c'').symm
  have hβC : ∀ c'', β (MvPowerSeries.C c'') = MvPowerSeries.C (ResidueField.mapEquiv E c'') := by
    intro c''
    simp [hβ, hrn, coneStratumL7Coeff, MvPowerSeries.renameEquiv]
  have hδC : ∀ c'', δ (MvPowerSeries.C (ResidueField.mapEquiv E c'')) = MvPowerSeries.C (ε c'') := by
    intro c''
    have h1 : β.symm (MvPowerSeries.C (ResidueField.mapEquiv E c'')) = MvPowerSeries.C c'' := by
      rw [RingEquiv.symm_apply_eq, hβC]
    simp only [hδ, RingEquiv.trans_apply, h1]
    simp [hγo, logDropInvCoeff]
  have hFI : ∀ z ∈ Ideal.span (Set.range (logDropFamily x Y e N nY nE (logVertexIdeal x Y e N nY nE))),
      F z = 0 := by
    intro z hz
    have hle : Ideal.span (Set.range (logDropFamily x Y e N nY nE (logVertexIdeal x Y e N nY nE))) ≤
        RingHom.ker F := by
      rw [Ideal.span_le]
      rintro _ ⟨k, rfl⟩
      rw [SetLike.mem_coe, RingHom.mem_ker]
      refine Fin.cases ?_ (fun j => ?_) k
      · simp only [logDropFamily, Fin.cons_zero]
        exact (hF (logVertexT x Y e N nY nE)).trans (by rw [RingHom.comp_apply, hψT, hT])
      · simp only [logDropFamily, Fin.cons_succ]
        exact (hF (logVertexE x Y e N nY nE j)).trans (by rw [RingHom.comp_apply, hψE, map_zero])
    exact hle hz
  obtain ⟨τo, hτo, hτoF⟩ := logDropInv_point hCc
    (Ideal.span (Set.range (logDropFamily x Y e N nY nE (logVertexIdeal x Y e N nY nE)))) F hFI Φo vC τ
    (fun c => by
      have hc1 : Φo (MvPowerSeries.C c) = πSo (ιS (ε.symm c)) := by
        rw [← hιo, RingEquiv.apply_symm_apply]
        exact RingHom.congr_fun hΦoC c
      obtain ⟨d', hd'⟩ := Ideal.Quotient.mk_surjective (ιS (ε.symm c))
      refine ⟨logDropMk x Y e N nY nE (algebraMap D _ d'), ?_, ?_⟩
      · rw [hc1, ← hd', hπ]
        try rfl
      · rw [hFm, hψD]
        change h (algebraMap _ _ (E (Ideal.Quotient.mk _ d'))) = vC (MvPowerSeries.C c)
        rw [hd', hιSC, ← hβφ, hβC, ← coneStratumL7_vertexRToE_C φh hYh]
        refine (hRE _).trans ?_
        have hCr : (MvPowerSeries.C (ResidueField.mapEquiv E (ε.symm c)) : MvPowerSeries (Fin a ⊕ Fin f)
            (ResidueField (Descent.Completion (logStratum D e)))) = MvPowerSeries.rename
              (⇑(Function.Embedding.inr : Fin f ↪ Fin a ⊕ Fin f))
                (MvPowerSeries.C (ResidueField.mapEquiv E (ε.symm c))) :=
          (MvPowerSeries.rename_C _ _).symm
        rw [hCr, hιg, ← hCr, hδC, RingEquiv.apply_symm_apply])
    (fun s => by
      induction s using Fin.addCases with
      | left j =>
        refine ⟨logDropMk x Y e N nY nE (logVertexY x Y e N nY nE j), ?_, ?_⟩
        · rw [hΦoX, Fin.append_left]
          try rfl
        · rw [hFm, hψY, hYv]
      | right t =>
        refine ⟨logDropMk x Y e N nY nE (algebraMap D _ (u t)), ?_, ?_⟩
        · rw [hΦoX, Fin.append_right]
          try rfl
        · rw [hFm, hψD, hUv])
    (fun s => hvm _ (logDropInv_X_mem s))

  let _ : Algebra (MvPowerSeries (Fin (a + f)) (ResidueField (logDropInvSo x Y e N nY nE))) (logDropInvSo x Y e N nY nE) := Φo.toAlgebra
  have hfinV : Module.Finite (MvPowerSeries (Fin (a + f)) (ResidueField (logDropInvSo x Y e N nY nE))) (logDropInvSo x Y e N nY nE) := hΦo.finite
  let gp : logDropInvSo x Y e N nY nE →ₐ[(MvPowerSeries (Fin (a + f)) (ResidueField (logDropInvSo x Y e N nY nE)))] (AlgebraicClosure (FractionRing (MvPowerSeries (Fin (a + f)) (ResidueField (logDropInvSo x Y e N nY nE))))) :=
    { toRingHom := τo, commutes' := fun r =>
        (RingHom.congr_fun hτo r).trans (RingHom.congr_fun hτv r) }
  have hgpx : gp (logDropInvMk x Y e N nY nE (logDropX x Y e N nY nE i)) = θ := by
    show τo (Ideal.Quotient.mk _ (logDropMk x Y e N nY nE (logVertexX x Y e N nY nE i))) = θ
    rw [hτoF, hFm, hψX, hh, RingHom.comp_apply, ← RingHom.comp_apply τ bC, hτb, hσx]
  have hCH := GeometricPoint.aeval_genericCharpoly gp
    (logDropInvMk x Y e N nY nE (logDropX x Y e N nY nE i))
  rw [hgpx] at hCH
  have hmap := hGo.map_eq i
  have hpc : projectionCharpoly (logDropInvSo x Y e N nY nE) Φo
      (logDropInvMk x Y e N nY nE (logDropX x Y e N nY nE i)) =
      genericCharpoly (MvPowerSeries (Fin (a + f)) (ResidueField (logDropInvSo x Y e N nY nE))) (logDropInvSo x Y e N nY nE)
        (logDropInvMk x Y e N nY nE (logDropX x Y e N nY nE i)) := by
    unfold projectionCharpoly
    rw [dif_pos hfinV]
  rw [Polynomial.IsRoot, IsScalarTower.algebraMap_eq (MvPowerSeries (Fin (a + f)) (ResidueField (logDropInvSo x Y e N nY nE))) (FractionRing (MvPowerSeries (Fin (a + f)) (ResidueField (logDropInvSo x Y e N nY nE)))) (AlgebraicClosure (FractionRing (MvPowerSeries (Fin (a + f)) (ResidueField (logDropInvSo x Y e N nY nE))))),
    ← Polynomial.map_map, hmap, hpc, Polynomial.eval_map, ← Polynomial.aeval_def]
  exact hCH

theorem logDropInv_le (hS : IsLogDropData (e := e) p₀ d g x Y u w N nY nE)
    [(logVertexIdeal x Y e N nY nE).IsPrime]
    [IsNoetherianRing (Localization.AtPrime (logVertexIdeal x Y e N nY nE))]
    (hG : IsLogGerm (logDropRing x Y e N nY nE)
      (logDropFamily x Y e N nY nE (logVertexIdeal x Y e N nY nE)) p₀ (d + 2))
    (hdim : ringKrullDim (logDropRing x Y e N nY nE) = ((a + f + (s + 1) : ℕ) : WithBot ℕ∞)) :
    logInv1 D e g ≤ logInv1 (logDropRing x Y e N nY nE)
      (logDropFamily x Y e N nY nE (logVertexIdeal x Y e N nY nE)) g := by
  classical
  have hD := hS.germ
  have := hD.isNoetherianRing
  obtain ⟨hntS, hDDS⟩ := logStratum_isClassDD hD
  obtain ⟨hnto, hDDo⟩ := logStratum_isClassDD hG
  have hgS : g.Good (ringChar (ResidueField D)) := hS.good _ hD.le_residueChar
  have hgo : g.Good (ringChar (ResidueField (logDropRing x Y e N nY nE))) :=
    hS.good _ hG.le_residueChar
  have : Fact (ringChar (ResidueField D)).Prime := ⟨hD.prime_residueChar⟩
  have : Fact (ringChar (ResidueField (logDropRing x Y e N nY nE))).Prime := ⟨hG.prime_residueChar⟩
  have := logStratumInv_residue_charP hD
  have := logStratumInv_residue_charP hG
  obtain ⟨n₀, hn₀, hdn₀, -⟩ := hD.equidimensional
  have hafs : a + f + s = n₀ := by
    have h1 := hS.lift.2.1
    rw [hdn₀] at h1
    exact_mod_cast h1.symm
  have hdimS : ringKrullDim (logStratum D e) < ((d + 2 : ℕ) : WithBot ℕ∞) := by
    refine lt_of_le_of_lt (ringKrullDim_quotient_le _) ?_
    rw [hdn₀]
    have : n₀ ≤ d := by
      have h2 := hS.dim_le
      rw [hdn₀] at h2
      exact_mod_cast h2
    exact_mod_cast (show n₀ < d + 2 by omega)
  have hdimo : ringKrullDim (logStratum (logDropRing x Y e N nY nE)
      (logDropFamily x Y e N nY nE (logVertexIdeal x Y e N nY nE))) < ((d + 2 : ℕ) : WithBot ℕ∞) := by
    obtain ⟨n₁, hn₁, hdn₁, -⟩ := hG.equidimensional
    refine lt_of_le_of_lt (ringKrullDim_quotient_le _) ?_
    rw [hdn₁]
    exact_mod_cast (show n₁ < d + 2 by omega)
  have hσ : Fintype.card (Fin (a + f)) ≤ d + 2 := by
    have : n₀ ≤ d := by
      have h2 := hS.dim_le
      rw [hdn₀] at h2
      exact_mod_cast h2
    simp only [Fintype.card_fin]
    omega

  obtain ⟨ιS, ΦS, F₀, hιS, hΦSC, hΦSX, hΦS, hsurjS, hF₀, hadmS⟩ :=
    logStratumInv_exists_data (x := x) (Y := Y) (u := u) hD hS.lift.1 hS.lift.2.1 hS.lift.2.2.1
      hS.lift.2.2.2.2
  have hredS := logStratumInv_isReductionProjection hD hDDS hS.lift.2.2.1 hS.lift.2.2.2.2 hΦS
    hΦSX hsurjS

  obtain ⟨πSo, hπ, ε, hε⟩ := logDropInv_residue hS hG
  set ιo := πSo.comp (ιS.comp ε.symm.toRingHom) with hιodef
  have hιo : ∀ c, residue _ (ιo c) = c := by
    intro c
    show residue _ (πSo (ιS (ε.symm c))) = c
    rw [← hε, hιS]
    exact ε.apply_symm_apply c
  have hιoε : ∀ c, ιo (ε c) = πSo (ιS c) := by
    intro c
    show πSo (ιS (ε.symm (ε c))) = πSo (ιS c)
    rw [RingEquiv.symm_apply_apply]
  obtain ⟨Φo, hΦoC, hΦoX, hΦo, hsurjo⟩ := logStratumInv_exists_projection hG
    (logDropLevel_span_eq hS) hdim hS.lift.2.2.1 (logDropLevel_x_mem hS) ιo hιo
  obtain ⟨Go, hGo⟩ := LocalInvariant.exists_isCharacteristicSystem hΦo
    (fun i => logStratumMk (logDropRing x Y e N nY nE)
      (logDropFamily x Y e N nY nE (logVertexIdeal x Y e N nY nE)) (logDropX x Y e N nY nE i))
  have hredo := logStratumInv_isReductionProjection hG hDDo hS.lift.2.2.1 (logDropLevel_x_mem hS)
    hΦo hΦoX hsurjo

  have hinvS : logInv1 D e g = F₀.inv g := by
    rw [logInv1, dif_pos hntS]
    exact ClassDD.inv_eq_inv hDDS g hgS hdimS hredS hsurjS hF₀
  have hinvo : logInv1 (logDropRing x Y e N nY nE)
      (logDropFamily x Y e N nY nE (logVertexIdeal x Y e N nY nE)) g = Go.inv g := by
    rw [logInv1, dif_pos hnto]
    exact ClassDD.inv_eq_inv hDDo g hgo hdimo hredo hsurjo hGo
  have hw₀ := logStratumInv_weights_nonneg (f := f) hS.lift.2.2.1
  have hopt : F₀.IsOptimal g 0 (Centre.standard _ hw₀) := by
    refine ⟨hadmS, ?_⟩
    show ENNReal.ofReal (g.psi (Fin.append (fun j => (w j : ℝ)) (fun _ : Fin f => (0 : ℝ)))) = _
    rw [logStratumInv_psi_append g _ (fun j => by exact_mod_cast (hS.lift.2.2.1 j).1.le) (by simpa using hσ),
      hS.lift.2.2.2.1, hinvS]
  have KP := fun i θ hθ => logDropInv_roots hS hDDS hΦSC hΦSX hΦS hsurjS hF₀ hadmS πSo hπ ε hιoε
    hΦoC hΦoX hΦo hGo i θ hθ
  rw [hinvS, hinvo, ← F₀.inv_initialSystem g hgS hσ _ hw₀ hopt,
    ← MonicSystem.inv_map_ringEquiv _ (logDropInvCoeff ε (Fin (a + f))) (Equiv.refl _) g]
  refine le_iInf₂ fun c C => le_iInf fun hC => ?_
  exact MonicSystem.inv_le _ g (coneStratum_admissible_of_roots KP hC)

end DropInv

end LargeCharacteristic.Mixed

end
