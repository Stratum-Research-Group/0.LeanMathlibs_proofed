import LargeCharacteristic.Mixed.LogGerm.Cone
import LargeCharacteristic.Mixed.LogDescent.GenericLogBaseChange
import LargeCharacteristic.Mixed.LogGerm.BaseChangeQuot
import LargeCharacteristic.Mixed.LogGerm.BaseChangeTay

set_option linter.style.haveILetI false

noncomputable section

universe u

open scoped ENNReal Classical TensorProduct

open IsLocalRing

namespace LargeCharacteristic.Mixed

section SolvData

variable {D : Type u} [CommRing D] [IsLocalRing D] {s : ℕ} {e : Fin s → D} {p₀ N₀ : ℕ}
  {Ng : ℕ} {g : Gauge Ng} {m a f : ℕ} {x : Fin m → D} {Y : Fin a → D} {u : Fin f → D}
  {w : Fin a → ℚ}

theorem logBaseChangeSolvable_data (hD : IsLogGerm D e p₀ N₀)
    (hL : IsLogGermLift (e := e) g x Y u w) {ε : Fin s → ℝ}
    (hmem : ε ∈ logOmega (e := e) x Y w) (hεpos : ∀ j, 0 < ε j) {N : ℕ} {nY : Fin a → ℕ}
    {nE : Fin s → ℕ} (hN : 0 < N) (hwN : ∀ j, w j = (nY j : ℚ) / N)
    (hεN : ∀ j, ε j = (nE j : ℝ) / N) :
    IsLogConeData (e := e) p₀ N₀ x Y u N nY nE := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hnY : ∀ j, 0 < nY j := fun j => by
    have h := (hL.2.2.1 j).1
    rw [hwN j] at h
    have hNq : (0 : ℚ) < N := by exact_mod_cast hN
    exact_mod_cast (div_pos_iff_of_pos_right hNq).1 h
  have hnE : ∀ j, 0 < nE j := fun j => by
    have h := hεpos j
    rw [hεN j] at h
    exact_mod_cast (div_pos_iff_of_pos_right hN').1 h
  have hweights : Fin.append (fun j => (nY j : ℝ)) (fun j => (nE j : ℝ)) =
      (N : ℝ) • Fin.append (fun j => ((w j : ℚ) : ℝ)) ε := by
    funext k
    refine Fin.addCases (fun j => ?_) (fun j => ?_) k
    · simp only [Pi.smul_apply, smul_eq_mul, Fin.append_left, hwN j, Rat.cast_div,
        Rat.cast_natCast]
      field_simp
    · simp only [Pi.smul_apply, smul_eq_mul, Fin.append_right, hεN j]
      field_simp
  refine
    { germ := hD
      preLift := hL.isLogPreLift g hD
      N_pos := hN
      nY_pos := hnY
      mem := fun i => ?_
      allowed := ?_ }
  · rw [hweights, valuativeLevel_smul_weights _ _ _ hN', div_self hN'.ne']
    exact hmem.2 i
  · by_cases hs : 0 < s
    · exact Or.inl ⟨⟨0, hs⟩, hnE _⟩
    · rcases hD.vertical with h0 | ⟨hs', -⟩
      · exact Or.inr h0
      · exact absurd hs' hs

end SolvData

section SolvTensor

variable {D₁ D₂ G₁ G₂ : Type*} [CommRing D₁] [CommRing D₂] [CommRing G₁] [CommRing G₂]
  [Algebra D₁ D₂] [Algebra D₁ G₁] [Algebra D₂ G₂]

def logBaseChangeSolvable_qmap (I₁ : Ideal D₁) (I₂ : Ideal D₂)
    (hI : I₁.map (algebraMap D₁ D₂) ≤ I₂) : D₁ ⧸ I₁ →+* D₂ ⧸ I₂ :=
  Ideal.quotientMap I₂ (algebraMap D₁ D₂) (Ideal.map_le_iff_le_comap.mp hI)

theorem logBaseChangeSolvable_qmap_mk (I₁ : Ideal D₁) (I₂ : Ideal D₂)
    (hI : I₁.map (algebraMap D₁ D₂) ≤ I₂) (d : D₁) :
    logBaseChangeSolvable_qmap I₁ I₂ hI (Ideal.Quotient.mk I₁ d) =
      Ideal.Quotient.mk I₂ (algebraMap D₁ D₂ d) :=
  Ideal.quotientMap_mk

theorem logBaseChangeSolvable_charpoly_algEquiv {R E E' : Type*} [CommRing R] [IsDomain R]
    [CommRing E] [CommRing E'] [Algebra R E] [Algebra R E'] [Module.Finite R E]
    [Module.Finite R E'] (F : E ≃ₐ[R] E') (z : E) :
    genericCharpoly R E' (F z) = genericCharpoly R E z := by
  unfold genericCharpoly
  let T : FractionRing R ⊗[R] E ≃ₐ[FractionRing R] FractionRing R ⊗[R] E' :=
    Algebra.TensorProduct.congr AlgEquiv.refl F
  have hT : T (1 ⊗ₜ z) = 1 ⊗ₜ F z := by simp [T]
  have key : T.toLinearEquiv.conj
      (Algebra.lmul (FractionRing R) (FractionRing R ⊗[R] E) (1 ⊗ₜ z)) =
      Algebra.lmul (FractionRing R) (FractionRing R ⊗[R] E') (1 ⊗ₜ F z) := by
    refine LinearMap.ext fun y => ?_
    rw [LinearEquiv.conj_apply_apply]
    show T ((1 ⊗ₜ z) * T.symm y) = (1 ⊗ₜ F z) * y
    rw [map_mul, AlgEquiv.apply_symm_apply, hT]
  rw [← key, LinearEquiv.charpoly_conj]

end SolvTensor

section SolvTensor2

theorem logBaseChangeSolvable_rank_algEquiv {R E E' : Type*} [CommRing R] [IsDomain R]
    [CommRing E] [CommRing E'] [Algebra R E] [Algebra R E'] (F : E ≃ₐ[R] E') :
    genericRank R E' = genericRank R E := by
  unfold genericRank
  exact ((F.toLinearEquiv.baseChange R (FractionRing R) E E').finrank_eq).symm

variable {D₁ D₂ R₁ R₂ G₁ G₂ : Type*} [CommRing D₁] [CommRing D₂] [CommRing R₁] [CommRing R₂]
  [CommRing G₁] [CommRing G₂] [Algebra D₁ D₂] [Algebra D₁ G₁] [Algebra D₂ G₂] [Algebra D₁ R₁]
  [Algebra D₂ R₂] [Algebra R₁ R₂] [Algebra R₁ G₁] [Algebra R₂ G₂] [Algebra D₁ R₂]
  [IsScalarTower D₁ D₂ R₂]

set_option linter.style.haveILetI false in

theorem logBaseChangeSolvable_tensor [IsDomain R₁] [IsDomain R₂]
    (hinjR : Function.Injective (algebraMap R₁ R₂))
    (hDR₁ : ∀ d, algebraMap R₁ G₁ (algebraMap D₁ R₁ d) = algebraMap D₁ G₁ d)
    (hDR₂ : ∀ d, algebraMap R₂ G₂ (algebraMap D₂ R₂ d) = algebraMap D₂ G₂ d)
    (hDR : ∀ d, algebraMap R₁ R₂ (algebraMap D₁ R₁ d) = algebraMap D₂ R₂ (algebraMap D₁ D₂ d))
    (hgen : Subring.closure (Set.range (algebraMap D₂ R₂) ∪ Set.range (algebraMap R₁ R₂)) = ⊤)
    {V : Type*} (X₁ : V → R₁)
    (hgen₁ : Subring.closure (Set.range (algebraMap D₁ R₁) ∪ Set.range X₁) = ⊤)
    (Φ : D₂ ⊗[D₁] G₁ ≃ₐ[D₂] G₂)
    (hΦX : ∀ v, Φ (1 ⊗ₜ algebraMap R₁ G₁ (X₁ v)) = algebraMap R₂ G₂ (algebraMap R₁ R₂ (X₁ v)))
    [Module.Finite R₁ G₁] [Module.Finite R₂ G₂] :
    genericRank R₂ G₂ = genericRank R₁ G₁ ∧
    ∀ (ι : FractionRing R₁ →+* FractionRing R₂),
      (∀ r, ι (algebraMap R₁ (FractionRing R₁) r) =
        algebraMap R₂ (FractionRing R₂) (algebraMap R₁ R₂ r)) →
      ∀ z : G₁, genericCharpoly R₂ G₂ (Φ (1 ⊗ₜ z)) = (genericCharpoly R₁ G₁ z).map ι := by
  classical
  have hD : ∀ d : D₁, (1 : D₂) ⊗ₜ[D₁] (algebraMap D₁ G₁ d) =
      algebraMap D₂ (D₂ ⊗[D₁] G₁) (algebraMap D₁ D₂ d) := by
    intro d
    rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
      Algebra.algebraMap_eq_smul_one (A := G₁), Algebra.algebraMap_eq_smul_one (A := D₂),
      TensorProduct.smul_tmul]
  have hΦ : ∀ r, Φ (1 ⊗ₜ algebraMap R₁ G₁ r) = algebraMap R₂ G₂ (algebraMap R₁ R₂ r) := by
    have h : Set.EqOn ((Φ.toRingHom.comp (Algebra.TensorProduct.includeRight (R := D₁) (A := D₂)
        (B := G₁)).toRingHom).comp (algebraMap R₁ G₁)) ((algebraMap R₂ G₂).comp (algebraMap R₁ R₂))
        (Set.range (algebraMap D₁ R₁) ∪ Set.range X₁) := by
      rintro _ (⟨d, rfl⟩ | ⟨v, rfl⟩)
      · change Φ (1 ⊗ₜ algebraMap R₁ G₁ (algebraMap D₁ R₁ d)) =
          algebraMap R₂ G₂ (algebraMap R₁ R₂ (algebraMap D₁ R₁ d))
        rw [hDR₁, hDR, hDR₂, hD, AlgEquiv.commutes]
      · exact hΦX v
    intro r
    have h' := RingHom.eqOn_set_closure h
    rw [hgen₁] at h'
    exact h' (Set.mem_univ r)
  letI : Algebra R₁ G₂ := ((algebraMap R₂ G₂).comp (algebraMap R₁ R₂)).toAlgebra
  haveI : IsScalarTower R₁ R₂ G₂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let β : G₁ →ₐ[R₁] G₂ :=
    { (Φ.toRingHom.comp (Algebra.TensorProduct.includeRight (R := D₁) (A := D₂)
        (B := G₁)).toRingHom) with commutes' := hΦ }
  have hβapp : ∀ z, β z = Φ (1 ⊗ₜ z) := fun _ => rfl
  let Ψ : R₂ ⊗[R₁] G₁ →ₐ[R₂] G₂ :=
    Algebra.TensorProduct.lift (Algebra.ofId R₂ G₂) β (fun _ _ => Commute.all _ _)
  have hΨ : ∀ r z, Ψ (r ⊗ₜ z) = algebraMap R₂ G₂ r * Φ (1 ⊗ₜ z) := by
    intro r z
    rw [Algebra.TensorProduct.lift_tmul, hβapp]
    rfl
  have hD₂C : ∀ d : D₂, algebraMap D₂ (R₂ ⊗[R₁] G₁) d = algebraMap D₂ R₂ d ⊗ₜ 1 := fun d =>
    Algebra.TensorProduct.algebraMap_apply d
  have hγ : ∀ d : D₁, (1 : R₂) ⊗ₜ[R₁] algebraMap D₁ G₁ d = algebraMap D₁ (R₂ ⊗[R₁] G₁) d := by
    intro d
    rw [Algebra.TensorProduct.algebraMap_apply, IsScalarTower.algebraMap_apply D₁ D₂ R₂,← hDR₁, Algebra.algebraMap_eq_smul_one (A := G₁), ← TensorProduct.smul_tmul,
      Algebra.smul_def, mul_one, hDR]
  let γ : G₁ →ₐ[D₁] R₂ ⊗[R₁] G₁ :=
    { (Algebra.TensorProduct.includeRight (R := R₁) (A := R₂) (B := G₁)).toRingHom with
      commutes' := hγ }
  let Ω : D₂ ⊗[D₁] G₁ →ₐ[D₂] R₂ ⊗[R₁] G₁ :=
    Algebra.TensorProduct.lift (Algebra.ofId D₂ (R₂ ⊗[R₁] G₁)) γ (fun _ _ => Commute.all _ _)
  have hΩ : ∀ d z, Ω (d ⊗ₜ z) = (algebraMap D₂ R₂ d ⊗ₜ 1) * (1 ⊗ₜ z) := by
    intro d z
    rw [Algebra.TensorProduct.lift_tmul]
    rfl
  have h1 : ∀ t, Ψ (Ω t) = Φ t := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul d z =>
      rw [hΩ, map_mul, hΨ, hΨ, ← Algebra.TensorProduct.one_def]
      simp only [map_one, one_mul, mul_one]
      rw [hDR₂, ← AlgEquiv.commutes Φ, ← map_mul, Algebra.TensorProduct.algebraMap_apply,
        Algebra.algebraMap_self, RingHom.id_apply, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
        one_mul]
    | add t₁ t₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂, map_add]
  have hR : ∀ r : R₂, Ω (Φ.symm (algebraMap R₂ G₂ r)) = r ⊗ₜ 1 := by
    have h : Set.EqOn ((Ω.toRingHom.comp Φ.symm.toRingHom).comp (algebraMap R₂ G₂))
        (Algebra.TensorProduct.includeLeftRingHom (R := R₁) (A := R₂) (B := G₁))
        (Set.range (algebraMap D₂ R₂) ∪ Set.range (algebraMap R₁ R₂)) := by
      rintro _ (⟨d, rfl⟩ | ⟨r, rfl⟩)
      · change Ω (Φ.symm (algebraMap R₂ G₂ (algebraMap D₂ R₂ d))) = algebraMap D₂ R₂ d ⊗ₜ 1
        rw [hDR₂, ← AlgEquiv.commutes Φ, AlgEquiv.symm_apply_apply, AlgHom.commutes, hD₂C]
      · change Ω (Φ.symm (algebraMap R₂ G₂ (algebraMap R₁ R₂ r))) = algebraMap R₁ R₂ r ⊗ₜ 1
        rw [← hΦ, AlgEquiv.symm_apply_apply, hΩ, map_one, ← Algebra.TensorProduct.one_def,
          one_mul, Algebra.algebraMap_eq_smul_one (A := G₁), ← TensorProduct.smul_tmul,
          Algebra.smul_def, mul_one]
    intro r
    have h' := RingHom.eqOn_set_closure h
    rw [hgen] at h'
    exact h' (Set.mem_univ r)
  have h2 : ∀ c, Ω (Φ.symm (Ψ c)) = c := by
    intro c
    induction c using TensorProduct.induction_on with
    | zero => simp
    | tmul r z =>
      rw [hΨ, map_mul, map_mul, hR, AlgEquiv.symm_apply_apply, hΩ, map_one,
        ← Algebra.TensorProduct.one_def, one_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
        one_mul]
    | add c₁ c₂ h₁ h₂ => rw [map_add, map_add, map_add, h₁, h₂]
  have hbij : Function.Bijective Ψ := by
    refine ⟨fun c₁ c₂ h => ?_, fun y => ⟨Ω (Φ.symm y), by rw [h1, AlgEquiv.apply_symm_apply]⟩⟩
    rw [← h2 c₁, ← h2 c₂, h]
  obtain ⟨eΨ, heΨ⟩ : ∃ E : (R₂ ⊗[R₁] G₁) ≃ₐ[R₂] G₂, ∀ c, E c = Ψ c :=
    ⟨AlgEquiv.ofBijective Ψ hbij, fun _ => rfl⟩
  refine ⟨(logBaseChangeSolvable_rank_algEquiv eΨ).trans
    (genericRank_baseChange (R' := R₂) hinjR (E := G₁)), fun ι hι z => ?_⟩
  have h3 : Φ (1 ⊗ₜ z) = eΨ ((1 : R₂) ⊗ₜ[R₁] z) := by
    rw [heΨ, hΨ, map_one, one_mul]
  rw [h3, logBaseChangeSolvable_charpoly_algEquiv eΨ ((1 : R₂) ⊗ₜ[R₁] z),
    genericCharpoly_baseChange hinjR z]
  congr 1
  refine IsLocalization.ringHom_ext (nonZeroDivisors R₁) (RingHom.ext fun r => ?_)
  rw [RingHom.comp_apply, RingHom.comp_apply, IsFractionRing.lift_algebraMap, hι]
  rfl

end SolvTensor2

section SolvCone

variable {D₁ D₂ : Type u} [CommRing D₁] [CommRing D₂] [IsLocalRing D₁] [IsLocalRing D₂]
  {s m a f f' : ℕ} {p₀ N₀ : ℕ}

theorem logBaseChangeSolvable_coneSystem_unique {x : Fin m → D₂} {Y : Fin a → D₂}
    {e : Fin s → D₂} {N : ℕ} {nY : Fin a → ℕ} {nE : Fin s → ℕ}
    [IsDomain (logConeBase x Y e N nY nE)]
    {F F' : MonicSystem (MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE)) (Fin m)}
    (hF : IsLogConeSystem x Y e N nY nE F) (hF' : IsLogConeSystem x Y e N nY nE F') : F = F' := by
  have hdeg : F.deg = F'.deg := hF.deg_eq.trans hF'.deg_eq.symm
  have hf : F.f = F'.f := by
    funext i
    refine Polynomial.map_injective _ (IsFractionRing.injective
      (MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE))
      (FractionRing (MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE)))) ?_
    rw [hF.map_eq i, hF'.map_eq i]
  cases F
  cases F'
  simp only at hdeg hf
  subst hdeg hf
  rfl

theorem logBaseChangeSolvable_ker_map (θ : D₁ →+* D₂) {x : Fin m → D₁} {Y : Fin a → D₁}
    {e : Fin s → D₁} {u : Fin f → D₁} {u' : Fin f' → D₂} {N : ℕ} {nY : Fin a → ℕ}
    {nE : Fin s → ℕ}
    (hS₁ : IsLogConeData (e := e) p₀ N₀ x Y u N nY nE)
    (hS₂ : IsLogConeData (e := fun j => θ (e j)) p₀ N₀ (fun i => θ (x i)) (fun j => θ (Y j)) u'
      N nY nE) :
    logConeKer (fun i => θ (x i)) (fun j => θ (Y j)) (fun j => θ (e j)) N nY nE =
      (logConeKer x Y e N nY nE).map θ := by
  rw [logConeKer_eq hS₁, logConeKer_eq hS₂, Ideal.map_span]
  congr 1
  ext z
  simp only [Set.mem_union, Set.mem_range, Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · rintro ((⟨i, rfl⟩ | ⟨j, rfl⟩) | ⟨j, hj, rfl⟩)
    · exact ⟨x i, Or.inl (Or.inl ⟨i, rfl⟩), rfl⟩
    · exact ⟨Y j, Or.inl (Or.inr ⟨j, rfl⟩), rfl⟩
    · exact ⟨e j, Or.inr ⟨j, hj, rfl⟩, rfl⟩
  · rintro ⟨w, ((⟨i, rfl⟩ | ⟨j, rfl⟩) | ⟨j, hj, rfl⟩), rfl⟩
    · exact Or.inl (Or.inl ⟨i, rfl⟩)
    · exact Or.inl (Or.inr ⟨j, rfl⟩)
    · exact Or.inr ⟨j, hj, rfl⟩

end SolvCone

section SolvCone2

variable {D₁ D₂ : Type u} [CommRing D₁] [CommRing D₂] [IsLocalRing D₁] [IsLocalRing D₂]
  [Algebra D₁ D₂] {s m a f f' : ℕ} {p₀ N₀ : ℕ} {x : Fin m → D₁} {Y : Fin a → D₁}
  {e : Fin s → D₁} {N : ℕ} {nY : Fin a → ℕ} {nE : Fin s → ℕ}

local notation "A₁" => logConeBase x Y e N nY nE
local notation "A₂" => logConeBase (fun i => algebraMap D₁ D₂ (x i)) (fun j => algebraMap D₁ D₂ (Y j)) (fun j => algebraMap D₁ D₂ (e j)) N nY nE
local notation "R₁" => MvPolynomial (LogConeVar a nE) A₁
local notation "R₂" => MvPolynomial (LogConeVar a nE) A₂
local notation "G₁" => logGr x Y e N nY nE
local notation "G₂" => logGr (fun i => algebraMap D₁ D₂ (x i)) (fun j => algebraMap D₁ D₂ (Y j)) (fun j => algebraMap D₁ D₂ (e j)) N nY nE

theorem logBaseChangeSolvable_coneMap_C {D : Type u} [CommRing D] {x' : Fin m → D}
    {Y' : Fin a → D} {e' : Fin s → D} (d : D) :
    logConeMap x' Y' e' N nY nE (MvPolynomial.C (Ideal.Quotient.mk _ d)) =
      algebraMap D (logGr x' Y' e' N nY nE) d := by
  rw [logConeMap, MvPolynomial.eval₂Hom_C, RingHom.kerLift_mk]

theorem logBaseChangeSolvable_coneMap_X {D : Type u} [CommRing D] {x' : Fin m → D}
    {Y' : Fin a → D} {e' : Fin s → D} (v : LogConeVar a nE) :
    logConeMap x' Y' e' N nY nE (MvPolynomial.X v) = logConeGen x' Y' e' N nY nE v := by
  rw [logConeMap, MvPolynomial.eval₂Hom_X']

set_option maxHeartbeats 1000000 in
set_option linter.style.haveILetI false in

theorem logBaseChangeSolvable_coneSystem [Module.Flat D₁ D₂] [IsLocalHom (algebraMap D₁ D₂)]
    {u : Fin f → D₁}
    {u' : Fin f' → D₂} (hS₁ : IsLogConeData (e := e) p₀ N₀ x Y u N nY nE)
    (hS₂ : IsLogConeData (e := fun j => algebraMap D₁ D₂ (e j)) p₀ N₀ (fun i => algebraMap D₁ D₂ (x i)) (fun j => algebraMap D₁ D₂ (Y j)) u'
      N nY nE)
    [IsDomain A₁] [IsDomain A₂] {F₁ : MonicSystem R₁ (Fin m)}
    (hF₁ : IsLogConeSystem x Y e N nY nE F₁) :
    ∃ θA : A₁ →+* A₂,
      Function.Injective θA ∧ (∀ d, θA (Ideal.Quotient.mk _ d) = Ideal.Quotient.mk _ (algebraMap D₁ D₂ d)) ∧
      IsLogConeSystem (fun i => algebraMap D₁ D₂ (x i)) (fun j => algebraMap D₁ D₂ (Y j)) (fun j => algebraMap D₁ D₂ (e j)) N nY nE
        (F₁.map (MvPolynomial.map θA)) := by
  classical
  haveI : Module.FaithfullyFlat D₁ D₂ := Module.FaithfullyFlat.of_flat_of_isLocalHom
  have hker : RingHom.ker (algebraMap D₂ G₂) = (RingHom.ker (algebraMap D₁ G₁)).map (algebraMap D₁ D₂) :=
    logBaseChangeSolvable_ker_map (algebraMap D₁ D₂) hS₁ hS₂
  let θA : A₁ →+* A₂ := logBaseChangeSolvable_qmap (RingHom.ker (algebraMap D₁ G₁))
    (RingHom.ker (algebraMap D₂ G₂)) hker.ge
  have hθA : ∀ d, θA (Ideal.Quotient.mk (RingHom.ker (algebraMap D₁ G₁)) d) =
      Ideal.Quotient.mk (RingHom.ker (algebraMap D₂ G₂)) (algebraMap D₁ D₂ d) := fun _ => rfl
  have hinj : Function.Injective θA := by
    refine Ideal.quotientMap_injective' ?_
    rw [hker]
    exact (Ideal.comap_map_eq_self_of_faithfullyFlat (B := D₂) _).le
  refine ⟨θA, hinj, hθA, ?_⟩
  letI : Algebra R₁ R₂ := (MvPolynomial.map θA).toAlgebra
  letI : Algebra R₁ G₁ := (logConeMap x Y e N nY nE).toAlgebra
  letI : Algebra R₂ G₂ :=
    (logConeMap (fun i => algebraMap D₁ D₂ (x i)) (fun j => algebraMap D₁ D₂ (Y j)) (fun j => algebraMap D₁ D₂ (e j)) N nY nE).toAlgebra
  haveI hfin₁ : Module.Finite R₁ G₁ := logConeMap_finite hS₁
  haveI hfin₂ : Module.Finite R₂ G₂ := logConeMap_finite hS₂
  obtain ⟨Φ, hΦx, hΦg⟩ := logGr_baseChange (D₂ := D₂) x Y e N nY nE
  have hDR₁ : ∀ d : D₁, algebraMap R₁ G₁ (algebraMap D₁ R₁ d) = algebraMap D₁ G₁ d := by
    intro d
    rw [MvPolynomial.algebraMap_apply, Ideal.Quotient.algebraMap_eq]
    exact logBaseChangeSolvable_coneMap_C d
  have hDR₂ : ∀ d : D₂, algebraMap R₂ G₂ (algebraMap D₂ R₂ d) = algebraMap D₂ G₂ d := by
    intro d
    rw [MvPolynomial.algebraMap_apply, Ideal.Quotient.algebraMap_eq]
    exact logBaseChangeSolvable_coneMap_C d
  have hDR : ∀ d : D₁, algebraMap R₁ R₂ (algebraMap D₁ R₁ d) =
      algebraMap D₂ R₂ (algebraMap D₁ D₂ d) := by
    intro d
    change MvPolynomial.map θA _ = _
    rw [MvPolynomial.algebraMap_apply, MvPolynomial.algebraMap_apply, Ideal.Quotient.algebraMap_eq,
      Ideal.Quotient.algebraMap_eq, MvPolynomial.map_C, hθA]
  have hgen : Subring.closure (Set.range (algebraMap D₂ R₂) ∪ Set.range (algebraMap R₁ R₂)) = ⊤ := by
    refine eq_top_iff.mpr fun r _ => ?_
    refine MvPolynomial.induction_on r (fun c => ?_) (fun p q hp hq => add_mem hp hq)
      (fun p v hp => mul_mem hp (Subring.subset_closure
        (Or.inr ⟨MvPolynomial.X v, MvPolynomial.map_X _ _⟩)))
    obtain ⟨d, rfl⟩ := Ideal.Quotient.mk_surjective c
    refine Subring.subset_closure (Or.inl ⟨d, ?_⟩)
    rw [MvPolynomial.algebraMap_apply, Ideal.Quotient.algebraMap_eq]
  have hgen₁ : Subring.closure (Set.range (algebraMap D₁ R₁) ∪
      Set.range (MvPolynomial.X : LogConeVar a nE → R₁)) = ⊤ := by
    refine eq_top_iff.mpr fun r _ => ?_
    refine MvPolynomial.induction_on r (fun c => ?_) (fun p q hp hq => add_mem hp hq)
      (fun p v hp => mul_mem hp (Subring.subset_closure (Or.inr ⟨v, rfl⟩)))
    obtain ⟨d, rfl⟩ := Ideal.Quotient.mk_surjective c
    refine Subring.subset_closure (Or.inl ⟨d, ?_⟩)
    rw [MvPolynomial.algebraMap_apply, Ideal.Quotient.algebraMap_eq]
  have hX₁ : ∀ v, algebraMap R₁ G₁ (MvPolynomial.X v) = logConeGen x Y e N nY nE v :=
    fun v => logBaseChangeSolvable_coneMap_X v
  have hX₂ : ∀ v, algebraMap R₂ G₂ (algebraMap R₁ R₂ (MvPolynomial.X v)) =
      logConeGen (fun i => algebraMap D₁ D₂ (x i)) (fun j => algebraMap D₁ D₂ (Y j))
        (fun j => algebraMap D₁ D₂ (e j)) N nY nE v := by
    intro v
    rw [show algebraMap R₁ R₂ (MvPolynomial.X v) = MvPolynomial.X v from MvPolynomial.map_X _ _]
    exact logBaseChangeSolvable_coneMap_X v
  have hΦX : ∀ v, Φ (1 ⊗ₜ algebraMap R₁ G₁ (MvPolynomial.X v)) =
      algebraMap R₂ G₂ (algebraMap R₁ R₂ (MvPolynomial.X v)) := by
    intro v
    rw [hX₁, hX₂]
    exact hΦg v
  have hinjR : Function.Injective (algebraMap R₁ R₂) := MvPolynomial.map_injective _ hinj
  obtain ⟨hrank, hchar⟩ := logBaseChangeSolvable_tensor (D₁ := D₁) (D₂ := D₂) hinjR hDR₁ hDR₂
    hDR hgen _ hgen₁ Φ hΦX
  let ι := IsFractionRing.lift (A := R₁) (K := FractionRing R₁)
    (g := (algebraMap R₂ (FractionRing R₂)).comp (algebraMap R₁ R₂))
    ((IsFractionRing.injective R₂ (FractionRing R₂)).comp hinjR)
  have hι : ∀ r, ι (algebraMap R₁ (FractionRing R₁) r) =
      algebraMap R₂ (FractionRing R₂) (algebraMap R₁ R₂ r) := fun r =>
    IsFractionRing.lift_algebraMap _ _
  refine ⟨?_, fun i => ?_⟩
  · rw [MonicSystem.map_deg, hF₁.deg_eq]
    exact hrank.symm
  · have hc₁ : logConeCharpoly x Y e N nY nE (logConeX x Y e N nY nE i) =
        genericCharpoly R₁ G₁ (logConeX x Y e N nY nE i) := by
      unfold logConeCharpoly
      exact dif_pos hfin₁
    have hc₂ : logConeCharpoly (fun i => algebraMap D₁ D₂ (x i)) (fun j => algebraMap D₁ D₂ (Y j)) (fun j => algebraMap D₁ D₂ (e j)) N nY nE
        (logConeX (fun i => algebraMap D₁ D₂ (x i)) (fun j => algebraMap D₁ D₂ (Y j)) (fun j => algebraMap D₁ D₂ (e j)) N nY nE i) =
        genericCharpoly R₂ G₂
          (logConeX (fun i => algebraMap D₁ D₂ (x i)) (fun j => algebraMap D₁ D₂ (Y j)) (fun j => algebraMap D₁ D₂ (e j)) N nY nE i) := by
      unfold logConeCharpoly
      exact dif_pos hfin₂
    have h1 := hF₁.map_eq i
    have h2 := hchar ι hι (logConeX x Y e N nY nE i)
    rw [hΦx] at h2
    have h3 : (F₁.f i).map ((algebraMap R₂ (FractionRing R₂)).comp (MvPolynomial.map θA)) =
        (F₁.f i).map (ι.comp (algebraMap R₁ (FractionRing R₁))) := by
      congr 1
      exact RingHom.ext fun r => (hι r).symm
    calc ((F₁.map (MvPolynomial.map θA)).f i).map (algebraMap R₂ (FractionRing R₂))
        = (F₁.f i).map ((algebraMap R₂ (FractionRing R₂)).comp (MvPolynomial.map θA)) :=
          Polynomial.map_map _ _ _
      _ = ((F₁.f i).map (algebraMap R₁ (FractionRing R₁))).map ι := by
          rw [h3, Polynomial.map_map]
      _ = (logConeCharpoly x Y e N nY nE (logConeX x Y e N nY nE i)).map ι := by rw [h1]
      _ = (genericCharpoly R₁ G₁ (logConeX x Y e N nY nE i)).map ι := by rw [hc₁]
      _ = _ := h2.symm
      _ = _ := hc₂.symm

end SolvCone2

section SolvAssembly

variable {O₁ O₂ D₁ D₂ : Type u} [CommRing O₁] [CommRing O₂] [CommRing D₁] [CommRing D₂]
  [IsLocalRing O₁] [IsLocalRing O₂] [IsLocalRing D₁] [IsLocalRing D₂] {p₀ N₀ : ℕ} [NeZero N₀]
  {s : ℕ}

theorem logBaseChangeSolvable_isLocalHom [IsNoetherianRing D₁] (ρ : O₁ →+* O₂) [IsLocalHom ρ]
    {ι₁ : O₁ →+* D₁}
    (hι₁ : LocalInvariant.IsLocalCompletion ι₁) {ι₂ : O₂ →+* D₂}
    (hι₂ : LocalInvariant.IsLocalCompletion ι₂) {θ : D₁ →+* D₂} (hθ : θ.comp ι₁ = ι₂.comp ρ) :
    IsLocalHom θ := by
  have : IsLocalHom ι₂ := LocalInvariant.baseChange_isLocalHom_of_isLocalCompletion hι₂
  have hm₁ : (maximalIdeal O₁).map ι₁ = maximalIdeal D₁ :=
    LocalInvariant.baseChange_map_maximalIdeal_of_isLocalCompletion hι₁
  have hle : (maximalIdeal D₁).map θ ≤ maximalIdeal D₂ := by
    rw [← hm₁, Ideal.map_map, hθ, Ideal.map_le_iff_le_comap]
    intro r hr
    rw [Ideal.mem_comap, RingHom.comp_apply, mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    exact (mem_maximalIdeal r).mp hr (isUnit_of_map_unit ρ r (isUnit_of_map_unit ι₂ _ hu))
  refine ⟨fun a ha => ?_⟩
  by_contra h
  exact (mem_maximalIdeal _).mp (hle (Ideal.mem_map_of_mem θ ((mem_maximalIdeal a).mpr h))) ha

end SolvAssembly

section SolvMain

variable {O₁ O₂ D₁ D₂ : Type u} [CommRing O₁] [CommRing O₂] [CommRing D₁] [CommRing D₂]
  [IsLocalRing O₁] [IsLocalRing O₂] [IsLocalRing D₁] [IsLocalRing D₂] {p₀ N₀ : ℕ} [NeZero N₀]
  {s : ℕ}

theorem logBaseChangeSolvable_coneSystem' (θ : D₁ →+* D₂) (hθ : θ.Flat) [IsLocalHom θ]
    {m a f f' : ℕ} {x : Fin m → D₁} {Y : Fin a → D₁} {e : Fin s → D₁} {N : ℕ}
    {nY : Fin a → ℕ} {nE : Fin s → ℕ} {u : Fin f → D₁} {u' : Fin f' → D₂}
    (hS₁ : IsLogConeData (e := e) p₀ N₀ x Y u N nY nE)
    (hS₂ : IsLogConeData (e := fun j => θ (e j)) p₀ N₀ (fun i => θ (x i)) (fun j => θ (Y j)) u'
      N nY nE)
    [IsDomain (logConeBase x Y e N nY nE)]
    [IsDomain (logConeBase (fun i => θ (x i)) (fun j => θ (Y j)) (fun j => θ (e j)) N nY nE)]
    {F₁ : MonicSystem (MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE)) (Fin m)}
    (hF₁ : IsLogConeSystem x Y e N nY nE F₁) :
    ∃ θA : logConeBase x Y e N nY nE →+*
        logConeBase (fun i => θ (x i)) (fun j => θ (Y j)) (fun j => θ (e j)) N nY nE,
      Function.Injective θA ∧ (∀ d, θA (Ideal.Quotient.mk _ d) = Ideal.Quotient.mk _ (θ d)) ∧
      IsLogConeSystem (fun i => θ (x i)) (fun j => θ (Y j)) (fun j => θ (e j)) N nY nE
        (F₁.map (MvPolynomial.map θA)) := by
  letI : Algebra D₁ D₂ := θ.toAlgebra
  haveI : Module.Flat D₁ D₂ := hθ
  haveI : IsLocalHom (algebraMap D₁ D₂) := ‹IsLocalHom θ›
  exact logBaseChangeSolvable_coneSystem hS₁ hS₂ hF₁

end SolvMain

section SolvInv

variable {O₁ O₂ D₁ D₂ : Type u} [CommRing O₁] [CommRing O₂] [CommRing D₁] [CommRing D₂]
  [IsLocalRing O₁] [IsLocalRing O₂] [IsLocalRing D₁] [IsLocalRing D₂] {p₀ N₀ : ℕ} [NeZero N₀]
  {s m a f f' : ℕ} {θ : D₁ →+* D₂} {x : Fin m → D₁} {Y : Fin a → D₁} {e : Fin s → D₁} {N : ℕ}
  {nY : Fin a → ℕ} {nE : Fin s → ℕ}

local notation "PP" => RingHom.ker (algebraMap D₁ (logGr x Y e N nY nE))
local notation "A₂" => logConeBase (fun i => θ (x i)) (fun j => θ (Y j)) (fun j => θ (e j)) N nY nE

theorem logBaseChangeSolvable_coe_map {V A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B) :
    (MvPolynomial.coeToMvPowerSeries.ringHom (σ := V) (R := B)).comp (MvPolynomial.map φ) =
      (MvPowerSeries.map φ).comp MvPolynomial.coeToMvPowerSeries.ringHom := by
  refine RingHom.ext fun q => MvPowerSeries.ext fun n => ?_
  simp only [RingHom.comp_apply, MvPolynomial.coeToMvPowerSeries.ringHom_apply,
    MvPolynomial.coeff_coe, MvPolynomial.coeff_map, MvPowerSeries.coeff_map]

theorem logBaseChangeSolvable_isLocalHom_mk {D : Type*} [CommRing D] [IsLocalRing D]
    {I : Ideal D} [IsLocalRing (D ⧸ I)] :
    IsLocalHom (Ideal.Quotient.mk I) := by
  refine ⟨fun d hd => ?_⟩
  by_contra h
  have hm : Ideal.Quotient.mk I d ∈ maximalIdeal (D ⧸ I) := by
    rw [← IsLocalRing.map_maximalIdeal_of_surjective (Ideal.Quotient.mk I)
      Ideal.Quotient.mk_surjective]
    exact Ideal.mem_map_of_mem _ ((mem_maximalIdeal d).mpr h)
  exact (mem_maximalIdeal _).mp hm hd

set_option maxHeartbeats 1000000 in

theorem logBaseChangeSolvable_inv_fs [IsNoetherianRing D₁] [IsNoetherianRing D₂] (g : Gauge N₀)
    (hg : ∀ p, p₀ ≤ p → g.Good p) (ρ : O₁ →+* O₂) [IsLocalHom ρ] {ι₁ : O₁ →+* D₁}
    (hι₁ : LocalInvariant.IsLocalCompletion ι₁) {ι₂ : O₂ →+* D₂}
    (hι₂ : LocalInvariant.IsLocalCompletion ι₂) (hflat : (ι₂.comp ρ).Flat)
    (hθ : θ.comp ι₁ = ι₂.comp ρ) (hS : IsRegularLocalRing (O₂ ⧸ (maximalIdeal O₁).map ρ))
    {ιB : Type*} (b : ιB → O₁)
    (hb : IsPBasis (ringChar (ResidueField O₁)) (fun i => residue O₁ (b i)))
    (d : ιB → Derivation ℤ (O₂ ⧸ (maximalIdeal O₁).map ρ) (O₂ ⧸ (maximalIdeal O₁).map ρ))
    (hd : ∀ i j, d i (Ideal.Quotient.mk ((maximalIdeal O₁).map ρ) (ρ (b j))) =
      if j = i then 1 else 0)
    {u : Fin f → D₁} {u' : Fin f' → D₂}
    (hS₁ : IsLogConeData (e := e) p₀ N₀ x Y u N nY nE)
    (hS₂ : IsLogConeData (e := fun j => θ (e j)) p₀ N₀ (fun i => θ (x i)) (fun j => θ (Y j)) u'
      N nY nE)
    (hpos : ∀ j, 0 < nE j) [IsDomain (logConeBase x Y e N nY nE)] [IsDomain A₂]
    (θA : logConeBase x Y e N nY nE →+* A₂)
    (hθA : ∀ d, θA (Ideal.Quotient.mk _ d) = Ideal.Quotient.mk _ (θ d))
    (F : MonicSystem (MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE)) (Fin m)) :
    logSystemInv g (F.map MvPolynomial.coeToMvPowerSeries.ringHom) ≤
      logSystemInv g ((F.map (MvPolynomial.map θA)).map
        MvPolynomial.coeToMvPowerSeries.ringHom) := by
  classical
  have hcomp₁ : IsAdicComplete (maximalIdeal D₁) D₁ := hS₁.germ.isAdicComplete
  have hpO : (ringChar (ResidueField O₁)).Prime := logBaseChangeQuot_prime_of_isPBasis hb
  haveI : Fact (ringChar (ResidueField O₁)).Prime := ⟨hpO⟩
  haveI : IsLocalHom ι₁ := LocalInvariant.baseChange_isLocalHom_of_isLocalCompletion hι₁
  haveI : CharP (ResidueField O₁) (ringChar (ResidueField O₁)) := ringChar.charP _
  haveI : CharP (ResidueField D₁) (ringChar (ResidueField O₁)) :=
    charP_of_injective_ringHom (ResidueField.map ι₁).injective _
  have hrc : ringChar (ResidueField D₁) = ringChar (ResidueField O₁) :=
    ringChar.eq (ResidueField D₁) _

  have hPprime : (PP).IsPrime := (logConeBase_equiv hS₁).1
  have hPm : PP ≤ maximalIdeal D₁ := IsLocalRing.le_maximalIdeal hPprime.ne_top
  have hker₁ := logConeKer_eq hS₁
  have hmemP : ∀ z, z ∈ Set.range x ∪ Set.range Y ∪ {z | ∃ j, 0 < nE j ∧ z = e j} → z ∈ PP := by
    intro z hz
    have : z ∈ logConeKer x Y e N nY nE := by rw [hker₁]; exact Ideal.subset_span hz
    exact this
  have heP : ∀ j, e j ∈ PP := fun j => hmemP _ (Or.inr ⟨j, hpos j, rfl⟩)
  have hpP : ((ringChar (ResidueField O₁) : ℕ) : D₁) ∈ PP := by
    rcases hS₁.germ.vertical with h0 | ⟨hs, hv⟩
    · rw [hrc] at h0
      rw [h0]
      exact zero_mem _
    · rw [hrc] at hv
      exact (Ideal.span_singleton_le_iff_mem _).mpr (heP ⟨0, hs⟩) (hv ⟨0, hs⟩)
  haveI : IsLocalRing (D₁ ⧸ PP) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
  haveI hmkloc : IsLocalHom (Ideal.Quotient.mk PP) := logBaseChangeSolvable_isLocalHom_mk
  haveI : IsAdicComplete (maximalIdeal (D₁ ⧸ PP)) (D₁ ⧸ PP) :=
    LargeCharacteristic.sepFinite_quotient_isAdicComplete PP hPprime.ne_top

  have hpA : ((ringChar (ResidueField O₁) : ℕ) : D₁ ⧸ PP) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk PP), Ideal.Quotient.eq_zero_iff_mem]
    exact hpP
  haveI : CharP (D₁ ⧸ PP) (ringChar (ResidueField O₁)) :=
    (CharP.charP_iff_prime_eq_zero hpO).2 hpA
  haveI : CharP (ResidueField (D₁ ⧸ PP)) (ringChar (ResidueField O₁)) :=
    (CharP.charP_iff_prime_eq_zero hpO).2 (by rw [← map_natCast (residue (D₁ ⧸ PP)), hpA, map_zero])
  haveI : Infinite (ResidueField (D₁ ⧸ PP)) := by
    haveI := hS₁.germ.infinite_residueField
    exact Infinite.of_injective _ (ResidueField.map (Ideal.Quotient.mk PP)).injective

  have hfilt : ∀ {k : ℕ} (n : Fin k → ℕ), (∀ j, 0 < n j) →
      (Finset.univ.filter fun j => n j = 0).card = 0 := fun n hn =>
    Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun j _ => (hn j).ne')
  obtain ⟨-, κ₁', _, ⟨eA₁⟩⟩ := logConeBase_equiv hS₁
  have hdim₁ : ringKrullDim (D₁ ⧸ PP) = f := by
    rw [ringKrullDim_eq_of_ringEquiv eA₁, ringKrullDim_mvPowerSeries, Fintype.card_fin,
      hfilt nE hpos, add_zero]
  have ht : Ideal.span (Set.range fun i => Ideal.Quotient.mk PP (u i)) =
      maximalIdeal (D₁ ⧸ PP) := by
    rw [← IsLocalRing.map_maximalIdeal_of_surjective (Ideal.Quotient.mk PP)
      Ideal.Quotient.mk_surjective, ← hS₁.preLift.1, Ideal.map_span]
    refine le_antisymm (Ideal.span_mono ?_) (Ideal.span_le.mpr ?_)
    · rintro _ ⟨i, rfl⟩
      exact ⟨u i, Or.inl (Or.inr ⟨i, rfl⟩), rfl⟩
    · rintro _ ⟨z, hz, rfl⟩
      rcases hz with ((hz | hz) | hz) | hz
      · rw [Ideal.Quotient.eq_zero_iff_mem.mpr (hmemP z (Or.inl (Or.inl hz)))]
        exact zero_mem _
      · rw [Ideal.Quotient.eq_zero_iff_mem.mpr (hmemP z (Or.inl (Or.inr hz)))]
        exact zero_mem _
      · obtain ⟨i, rfl⟩ := hz
        exact Ideal.subset_span ⟨i, rfl⟩
      · obtain ⟨j, rfl⟩ := hz
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr (heP j)]
        exact zero_mem _

  let ψ : O₁ →+* D₁ ⧸ PP := (Ideal.Quotient.mk PP).comp ι₁
  haveI : IsLocalHom ψ := by
    refine ⟨fun r hr => ?_⟩
    exact isUnit_of_map_unit ι₁ r (isUnit_of_map_unit (Ideal.Quotient.mk PP) _ hr)
  have hψbij : Function.Bijective (ResidueField.map ψ) := by
    refine ⟨(ResidueField.map ψ).injective, fun c => ?_⟩
    obtain ⟨z, rfl⟩ := residue_surjective c
    obtain ⟨dz, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨r, hr⟩ := LocalInvariant.baseChange_residue_surjective_of_isLocalCompletion hι₁
      (residue D₁ dz)
    refine ⟨residue O₁ r, ?_⟩
    rw [ResidueField.map_residue, ← sub_eq_zero, ← map_sub, residue_eq_zero_iff]
    have h1 : ι₁ r - dz ∈ maximalIdeal D₁ := by
      rw [← residue_eq_zero_iff, map_sub, hr, sub_self]
    have h2 := Ideal.mem_map_of_mem (Ideal.Quotient.mk PP) h1
    rw [IsLocalRing.map_maximalIdeal_of_surjective (Ideal.Quotient.mk PP)
      Ideal.Quotient.mk_surjective, map_sub] at h2
    exact h2
  have hB : IsPBasis (ringChar (ResidueField O₁))
      (fun i => residue (D₁ ⧸ PP) (Ideal.Quotient.mk PP (ι₁ (b i)))) := by
    have h := logBaseChangeTay_isPBasis_of_bijective hb (ResidueField.map ψ) hψbij
    simp only [ResidueField.map_residue] at h
    exact h

  obtain ⟨φ₁, hbij₁, hred₁, hφ₁B, -, -⟩ := logBaseChangeTay_cohen
    (p := ringChar (ResidueField O₁)) (A := D₁ ⧸ PP) hdim₁ _ ht hB
    (fun i => Ideal.Quotient.mk PP (ι₁ (b i))) (fun i => rfl)
  have hQ₁ : IsClassDD (D₁ ⧸ PP) :=
    logBaseChangeTay_isClassDD φ₁ hbij₁ hred₁.isProjection

  have hker₂ : RingHom.ker (algebraMap D₂ (logGr (fun i => θ (x i)) (fun j => θ (Y j))
      (fun j => θ (e j)) N nY nE)) = Ideal.map θ PP := logBaseChangeSolvable_ker_map θ hS₁ hS₂
  let e₂ : (D₂ ⧸ Ideal.map θ PP) ≃+* A₂ := Ideal.quotEquivOfEq hker₂.symm
  haveI : Nontrivial (D₂ ⧸ Ideal.map θ PP) := e₂.toEquiv.nontrivial
  haveI : IsLocalRing (D₂ ⧸ Ideal.map θ PP) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
  obtain ⟨-, s', e', φ₂, θ₀, j, hred₂, hs', hTay, hsq, -, hsurj⟩ :=
    logBaseChangeQuot_fs_of ρ hι₁ hι₂ hflat hθ hS b hb d hd PP hPm hpP hQ₁ φ₁ hred₁ hφ₁B
  have hbij₂ : Function.Bijective φ₂ := ⟨hred₂.isProjection.injective, hsurj hbij₁.2⟩
  haveI : Fintype s' := hs'.fintype
  haveI : CharP (ResidueField (D₂ ⧸ Ideal.map θ PP)) (ringChar (ResidueField O₁)) :=
    charP_of_injective_ringHom j.injective _

  have hcardV : Fintype.card (LogConeVar a nE) = a + s := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_subtype,
      Finset.filter_true_of_mem (fun j _ => hpos j), Finset.card_univ, Fintype.card_fin]
  obtain ⟨n₁, hn₁, hdn₁, -⟩ := hS₁.germ.equidimensional
  rw [hS₁.preLift.2.1] at hdn₁
  have hn₁' : a + f + s = n₁ := by exact_mod_cast hdn₁
  obtain ⟨n₂, hn₂, hdn₂, -⟩ := hS₂.germ.equidimensional
  rw [hS₂.preLift.2.1] at hdn₂
  have hn₂' : a + f' + s = n₂ := by exact_mod_cast hdn₂
  obtain ⟨-, κ₂', _, ⟨eA₂⟩⟩ := logConeBase_equiv hS₂
  have hdim₂ : f + (Fintype.card s' + e') = f' := by
    have h1 := ringKrullDim_eq_of_ringEquiv ((RingEquiv.ofBijective φ₂ hbij₂).trans (e₂.trans eA₂))
    rw [ringKrullDim_mvPowerSeries, ringKrullDim_mvPowerSeries, Fintype.card_sum,
      Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, hfilt nE hpos,
      add_zero] at h1
    exact_mod_cast h1
  have hp₀ : p₀ ≤ ringChar (ResidueField O₁) := hrc ▸ hS₁.germ.le_residueChar
  have key := logBaseChangeTay_systemInv_tay (p := ringChar (ResidueField O₁))
    (Ideal.quotientMap (Ideal.map θ PP) θ Ideal.le_comap_map) hTay φ₁ hbij₁ φ₂ hbij₂ hsq g
    (hg _ hp₀) (V := LogConeVar a nE) (by rw [hcardV]; omega) (by rw [hcardV]; omega)
    (F.map MvPolynomial.coeToMvPowerSeries.ringHom)
  have hH6 := logBaseChangeTay_systemInv_mapEquiv g e₂
    ((F.map MvPolynomial.coeToMvPowerSeries.ringHom).map
      (MvPowerSeries.map (Ideal.quotientMap (Ideal.map θ PP) θ Ideal.le_comap_map)))
  have hθAeq : θA = e₂.toRingHom.comp (Ideal.quotientMap (Ideal.map θ PP) θ Ideal.le_comap_map) := by
    refine Ideal.Quotient.ringHom_ext (RingHom.ext fun z => ?_)
    rw [RingHom.comp_apply, hθA, RingHom.comp_apply, RingHom.comp_apply, Ideal.quotientMap_mk]
    rfl
  have hsys : (F.map (MvPolynomial.map θA)).map MvPolynomial.coeToMvPowerSeries.ringHom =
      ((F.map MvPolynomial.coeToMvPowerSeries.ringHom).map
        (MvPowerSeries.map (Ideal.quotientMap (Ideal.map θ PP) θ Ideal.le_comap_map))).map
          (MvPowerSeries.map e₂.toRingHom) := by
    rw [MonicSystem.map_map, MonicSystem.map_map, MonicSystem.map_map,
      logBaseChangeSolvable_coe_map, hθAeq, MvPowerSeries.map_comp, RingHom.comp_assoc]
  rw [hsys, hH6, key]

set_option maxHeartbeats 1000000 in

theorem logBaseChangeSolvable_inv_sep [IsNoetherianRing D₁] [IsNoetherianRing D₂] (g : Gauge N₀)
    (hg : ∀ p, p₀ ≤ p → g.Good p) (ρ : O₁ →+* O₂) [IsLocalHom ρ] {ι₁ : O₁ →+* D₁}
    (hι₁ : LocalInvariant.IsLocalCompletion ι₁) {ι₂ : O₂ →+* D₂}
    (hι₂ : LocalInvariant.IsLocalCompletion ι₂) (hflat : (ι₂.comp ρ).Flat)
    (hθ : θ.comp ι₁ = ι₂.comp ρ) (hS : (maximalIdeal O₁).map ρ = maximalIdeal O₂)
    (hj : IsPSeparable (ringChar (ResidueField O₁)) (ResidueField.map ρ))
    {u : Fin f → D₁} {u' : Fin f' → D₂}
    (hS₁ : IsLogConeData (e := e) p₀ N₀ x Y u N nY nE)
    (hS₂ : IsLogConeData (e := fun j => θ (e j)) p₀ N₀ (fun i => θ (x i)) (fun j => θ (Y j)) u'
      N nY nE)
    (hpos : ∀ j, 0 < nE j) [IsDomain (logConeBase x Y e N nY nE)] [IsDomain A₂]
    (θA : logConeBase x Y e N nY nE →+* A₂)
    (hθA : ∀ d, θA (Ideal.Quotient.mk _ d) = Ideal.Quotient.mk _ (θ d))
    (F : MonicSystem (MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE)) (Fin m)) :
    logSystemInv g (F.map MvPolynomial.coeToMvPowerSeries.ringHom) ≤
      logSystemInv g ((F.map (MvPolynomial.map θA)).map
        MvPolynomial.coeToMvPowerSeries.ringHom) := by
  classical
  have hcomp₁ : IsAdicComplete (maximalIdeal D₁) D₁ := hS₁.germ.isAdicComplete
  haveI : IsLocalHom ι₁ := LocalInvariant.baseChange_isLocalHom_of_isLocalCompletion hι₁
  have hpD : (ringChar (ResidueField D₁)).Prime := hS₁.germ.prime_residueChar
  haveI : CharP (ResidueField D₁) (ringChar (ResidueField D₁)) := ringChar.charP _
  haveI : CharP (ResidueField O₁) (ringChar (ResidueField D₁)) :=
    (RingHom.charP_iff_charP (ResidueField.map ι₁) _).mpr inferInstance
  have hrc : ringChar (ResidueField D₁) = ringChar (ResidueField O₁) :=
    (ringChar.eq (ResidueField O₁) _).symm
  have hpO : (ringChar (ResidueField O₁)).Prime := hrc ▸ hpD
  haveI : Fact (ringChar (ResidueField O₁)).Prime := ⟨hpO⟩
  haveI : CharP (ResidueField O₁) (ringChar (ResidueField O₁)) := ringChar.charP _
  haveI : CharP (ResidueField D₁) (ringChar (ResidueField O₁)) :=
    charP_of_injective_ringHom (ResidueField.map ι₁).injective _

  have hPprime : (PP).IsPrime := (logConeBase_equiv hS₁).1
  have hPm : PP ≤ maximalIdeal D₁ := IsLocalRing.le_maximalIdeal hPprime.ne_top
  have hker₁ := logConeKer_eq hS₁
  have hmemP : ∀ z, z ∈ Set.range x ∪ Set.range Y ∪ {z | ∃ j, 0 < nE j ∧ z = e j} → z ∈ PP := by
    intro z hz
    have : z ∈ logConeKer x Y e N nY nE := by rw [hker₁]; exact Ideal.subset_span hz
    exact this
  have heP : ∀ j, e j ∈ PP := fun j => hmemP _ (Or.inr ⟨j, hpos j, rfl⟩)
  have hpP : ((ringChar (ResidueField O₁) : ℕ) : D₁) ∈ PP := by
    rcases hS₁.germ.vertical with h0 | ⟨hs, hv⟩
    · rw [hrc] at h0
      rw [h0]
      exact zero_mem _
    · rw [hrc] at hv
      exact (Ideal.span_singleton_le_iff_mem _).mpr (heP ⟨0, hs⟩) (hv ⟨0, hs⟩)
  haveI : IsLocalRing (D₁ ⧸ PP) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
  haveI hmkloc : IsLocalHom (Ideal.Quotient.mk PP) := logBaseChangeSolvable_isLocalHom_mk
  haveI : IsAdicComplete (maximalIdeal (D₁ ⧸ PP)) (D₁ ⧸ PP) :=
    LargeCharacteristic.sepFinite_quotient_isAdicComplete PP hPprime.ne_top
  have hpA : ((ringChar (ResidueField O₁) : ℕ) : D₁ ⧸ PP) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk PP), Ideal.Quotient.eq_zero_iff_mem]
    exact hpP
  haveI : CharP (D₁ ⧸ PP) (ringChar (ResidueField O₁)) :=
    (CharP.charP_iff_prime_eq_zero hpO).2 hpA
  haveI : CharP (ResidueField (D₁ ⧸ PP)) (ringChar (ResidueField O₁)) :=
    (CharP.charP_iff_prime_eq_zero hpO).2 (by rw [← map_natCast (residue (D₁ ⧸ PP)), hpA, map_zero])
  haveI : Infinite (ResidueField (D₁ ⧸ PP)) := by
    haveI := hS₁.germ.infinite_residueField
    exact Infinite.of_injective _ (ResidueField.map (Ideal.Quotient.mk PP)).injective
  have hfilt : ∀ {k : ℕ} (n : Fin k → ℕ), (∀ j, 0 < n j) →
      (Finset.univ.filter fun j => n j = 0).card = 0 := fun n hn =>
    Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun j _ => (hn j).ne')
  obtain ⟨-, κ₁', _, ⟨eA₁⟩⟩ := logConeBase_equiv hS₁
  have hdim₁ : ringKrullDim (D₁ ⧸ PP) = f := by
    rw [ringKrullDim_eq_of_ringEquiv eA₁, ringKrullDim_mvPowerSeries, Fintype.card_fin,
      hfilt nE hpos, add_zero]
  have ht : Ideal.span (Set.range fun i => Ideal.Quotient.mk PP (u i)) =
      maximalIdeal (D₁ ⧸ PP) := by
    rw [← IsLocalRing.map_maximalIdeal_of_surjective (Ideal.Quotient.mk PP)
      Ideal.Quotient.mk_surjective, ← hS₁.preLift.1, Ideal.map_span]
    refine le_antisymm (Ideal.span_mono ?_) (Ideal.span_le.mpr ?_)
    · rintro _ ⟨i, rfl⟩
      exact ⟨u i, Or.inl (Or.inr ⟨i, rfl⟩), rfl⟩
    · rintro _ ⟨z, hz, rfl⟩
      rcases hz with ((hz | hz) | hz) | hz
      · rw [Ideal.Quotient.eq_zero_iff_mem.mpr (hmemP z (Or.inl (Or.inl hz)))]
        exact zero_mem _
      · rw [Ideal.Quotient.eq_zero_iff_mem.mpr (hmemP z (Or.inl (Or.inr hz)))]
        exact zero_mem _
      · obtain ⟨i, rfl⟩ := hz
        exact Ideal.subset_span ⟨i, rfl⟩
      · obtain ⟨j, rfl⟩ := hz
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr (heP j)]
        exact zero_mem _

  obtain ⟨B, hB⟩ := exists_isPBasis (p := ringChar (ResidueField O₁)) (ResidueField (D₁ ⧸ PP))
  obtain ⟨φ₁, hbij₁, hred₁, -, -, -⟩ := logBaseChangeTay_cohen
    (p := ringChar (ResidueField O₁)) (A := D₁ ⧸ PP) hdim₁ _ ht hB
    (fun z : B => (residue_surjective (z : ResidueField (D₁ ⧸ PP))).choose)
    (fun z => (residue_surjective (z : ResidueField (D₁ ⧸ PP))).choose_spec)
  have hQ₁ : IsClassDD (D₁ ⧸ PP) :=
    logBaseChangeTay_isClassDD φ₁ hbij₁ hred₁.isProjection

  have hker₂ : RingHom.ker (algebraMap D₂ (logGr (fun i => θ (x i)) (fun j => θ (Y j))
      (fun j => θ (e j)) N nY nE)) = Ideal.map θ PP := logBaseChangeSolvable_ker_map θ hS₁ hS₂
  let e₂ : (D₂ ⧸ Ideal.map θ PP) ≃+* A₂ := Ideal.quotEquivOfEq hker₂.symm
  haveI : Nontrivial (D₂ ⧸ Ideal.map θ PP) := e₂.toEquiv.nontrivial
  haveI : IsLocalRing (D₂ ⧸ Ideal.map θ PP) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
  obtain ⟨-, φ₂, j, hred₂, hjsep, hsq, -, hsurj⟩ :=
    logBaseChangeQuot_sep_of ρ hι₁ hι₂ hflat hθ hS hj hpO PP hPm hpP hQ₁ φ₁ hred₁
  have hbij₂ : Function.Bijective φ₂ := ⟨hred₂.isProjection.injective, hsurj hbij₁.2⟩
  haveI : CharP (ResidueField (D₂ ⧸ Ideal.map θ PP)) (ringChar (ResidueField O₁)) :=
    charP_of_injective_ringHom j.injective _

  have hcardV : Fintype.card (LogConeVar a nE) = a + s := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_subtype,
      Finset.filter_true_of_mem (fun j _ => hpos j), Finset.card_univ, Fintype.card_fin]
  obtain ⟨n₁, hn₁, hdn₁, -⟩ := hS₁.germ.equidimensional
  rw [hS₁.preLift.2.1] at hdn₁
  have hn₁' : a + f + s = n₁ := by exact_mod_cast hdn₁
  have hp₀ : p₀ ≤ ringChar (ResidueField O₁) := hrc ▸ hS₁.germ.le_residueChar
  have key := logBaseChangeTay_systemInv_sep (p := ringChar (ResidueField O₁))
    (Ideal.quotientMap (Ideal.map θ PP) θ Ideal.le_comap_map) hjsep φ₁ hbij₁ φ₂ hbij₂ hsq g
    (hg _ hp₀) (V := LogConeVar a nE) (by rw [hcardV]; omega)
    (F.map MvPolynomial.coeToMvPowerSeries.ringHom)
  have hH6 := logBaseChangeTay_systemInv_mapEquiv g e₂
    ((F.map MvPolynomial.coeToMvPowerSeries.ringHom).map
      (MvPowerSeries.map (Ideal.quotientMap (Ideal.map θ PP) θ Ideal.le_comap_map)))
  have hθAeq : θA = e₂.toRingHom.comp (Ideal.quotientMap (Ideal.map θ PP) θ Ideal.le_comap_map) := by
    refine Ideal.Quotient.ringHom_ext (RingHom.ext fun z => ?_)
    rw [RingHom.comp_apply, hθA, RingHom.comp_apply, RingHom.comp_apply, Ideal.quotientMap_mk]
    rfl
  have hsys : (F.map (MvPolynomial.map θA)).map MvPolynomial.coeToMvPowerSeries.ringHom =
      ((F.map MvPolynomial.coeToMvPowerSeries.ringHom).map
        (MvPowerSeries.map (Ideal.quotientMap (Ideal.map θ PP) θ Ideal.le_comap_map))).map
          (MvPowerSeries.map e₂.toRingHom) := by
    rw [MonicSystem.map_map, MonicSystem.map_map, MonicSystem.map_map,
      logBaseChangeSolvable_coe_map, hθAeq, MvPowerSeries.map_comp, RingHom.comp_assoc]
  rw [hsys, hH6, key]

end SolvInv

end LargeCharacteristic.Mixed

end
