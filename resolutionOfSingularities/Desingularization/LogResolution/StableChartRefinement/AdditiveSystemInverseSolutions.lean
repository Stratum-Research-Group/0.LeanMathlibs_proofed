import Desingularization.LogResolution.StableChartRefinement.AdditiveSystemFamilySolutions
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace StableToricRefinement
namespace FamilyEquivariance
namespace AdditiveSystems
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}
variable [Desingularization.LogResolution.IsPerfectPrimeField k]

theorem mem_adjoinTuple_of_mem_centerSubalgebraAdjoin {K' : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) K') (f : Ω) (hf : f ∈ centerSubalgebraSupAdjoin C a) :
    f ∈ adjoinTuple K' a := by
  have ha : ∀ i, a i ∈ adjoinTuple K' a := fun i =>
    (le_sup_right : adjoin k (Set.range a) ≤ adjoinTuple K' a) (subset_adjoin k _ ⟨i, rfl⟩)
  have hle : C.R ⊔ Algebra.adjoin k (Set.range a) ≤ (adjoinTuple K' a).toSubalgebra :=
    sup_le (fun x hx => (le_sup_left : K' ≤ adjoinTuple K' a) (mem_of_mem_centerRing C x hx))
      (Algebra.adjoin_le (by rintro _ ⟨i, rfl⟩; exact ha i))
  obtain ⟨x, hx, y, hy, -, rfl⟩ := hf
  exact div_mem (hle hx) (hle hy)

theorem symm_apply_eq_toAlgEquiv_symm_of_mem_adjoinTuple (t : Fin n) (g : Ω ≃ₐ[k] Ω) (hi : ∀ y, ‖g y‖ = ‖y‖) (hg : ∀ f ∈ adjoinTuple K a, g f = (FF t).g f) :
    ∀ z ∈ adjoinTuple K a, g.symm z = (FF t).g.symm z := by
  have ga : ∀ i, g (a i) = a i := fun i => by
    rw [hg _ ((le_sup_right : adjoin k (Set.range a) ≤ adjoinTuple K a) (subset_adjoin k _ ⟨i, rfl⟩)), (FF t).apply_param_eq]
  have hle : adjoinTuple K a ≤ equalizerField (g.symm : Ω →ₐ[k] Ω) ((FF t).g.symm : Ω →ₐ[k] Ω) := by
    refine sup_le (fun f hf => symm_eq_automorphismFamily_symm (FF t) g hi hg f hf) ?_
    rw [adjoin_le_iff]; rintro _ ⟨i, rfl⟩
    show g.symm (a i) = (FF t).g.symm (a i)
    rw [(AlgEquiv.symm_apply_eq _).mpr (ga i).symm, (AlgEquiv.symm_apply_eq _).mpr ((FF t).apply_param_eq i).symm]
  intro z hz; exact hle hz

theorem inv_mem_localHenselization_of_norm_eq_one (hP1 : ExistsProductChart k Ω) (hLF : ChartHenselizationClosed k Ω (normValuation Ω)) (hGK : IsGaussTuple (normValuation Ω) K.val a 1)
    (S₂ : Subalgebra k Ω) (hS₂' : (S₂ : Set Ω) = localHenselization κg (normValuation Ω) (centerSubalgebraSupAdjoin X.C₂ a)) :
    ∀ f ∈ S₂, ‖f‖ = 1 → f⁻¹ ∈ S₂ := by
  obtain ⟨C', hC', -, hG', -⟩ := hP1 K X.C₂ N a hGK
  obtain ⟨⟨S', hS', -, -, hinv⟩, -⟩ := hLF _ _ C' (hG' _ X.secondChart_isCenterOfFiniteType)
  have e : (S' : Set Ω) = S₂ := by rw [hS', hC', hS₂']
  intro f hf h1
  have hf' : f ∈ S' := by rw [← SetLike.mem_coe, e]; exact hf
  have : normValuation Ω f = 1 := by
    have h : ‖f‖₊ = 1 := by ext; simpa using h1
    exact h
  have := hinv f hf' this
  rw [← SetLike.mem_coe, ← e]; exact this

theorem norm_apply_eq_one_of_isCentredPoint {S₂ : Subalgebra k Ω} {r : ℕ} {x : Fin r → Ω} {π : S₂ →ₐ[k] Ω} (hπ : IsCentredPoint S₂ x π)
    (hinv : ∀ f ∈ S₂, ‖f‖ = 1 → f⁻¹ ∈ S₂) (d : S₂) (hd : ‖(d : Ω)‖ = 1) : ‖π d‖ = 1 := by
  have hd0 : (d : Ω) ≠ 0 := by intro h; rw [h, norm_zero] at hd; exact zero_ne_one hd
  let di : S₂ := ⟨(d : Ω)⁻¹, hinv _ d.2 hd⟩
  have hm : d * di = 1 := Subtype.ext (mul_inv_cancel₀ hd0)
  have h1 : π d * π di = 1 := by rw [← map_mul, hm, map_one]
  have n1 : ‖π d‖ * ‖π di‖ = 1 := by rw [← norm_mul, h1, norm_one]
  have a1 := (hπ.1 d).1
  have a2 := (hπ.1 di).1
  by_contra hne
  have hlt : ‖π d‖ < 1 := lt_of_le_of_ne a1 hne
  have : ‖π d‖ * ‖π di‖ < 1 := by
    calc ‖π d‖ * ‖π di‖ ≤ ‖π d‖ * 1 := mul_le_mul_of_nonneg_left a2 (norm_nonneg _)
      _ < 1 := by rw [mul_one]; exact hlt
  linarith

theorem additiveSystemValue_congr {e : ℕ} (ψ : Fin e ⊕ Fin e → Polynomial Ω) (c c' : Ω → Ω)
    (h : ∀ j i, c ((ψ j).coeff i) = c' ((ψ j).coeff i)) (s s' : Fin e → Ω) :
    additiveSystemValue p ψ c s s' = additiveSystemValue p ψ c' s s' := by
  unfold additiveSystemValue Polynomial.sum
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  show c ((ψ j).coeff i) * _ = c' ((ψ j).coeff i) * _
  rw [h j i]

theorem exists_isAdditiveSystemSolution_mapByFamily_symm (hP1 : ExistsProductChart k Ω) (hLF : ChartHenselizationClosed k Ω (normValuation Ω)) (hSys : AdditiveSystemsSolvable p Ω)
    (hGS : SolutionsPreserveGeneric (X := X) (Y := Y)) (hPN : PointsNearAutExtend (X := X) (Y := Y)) (hGI : IsGenericAtIdentity (X := X) (Y := Y))
    (Z : GaussExtension Y) (D : Desingularization.HenselianFunctions.TranslationDynamics (ChartDynamics.Point Z) (Fin X.e → Ω)) (J : Set (Fin n))
    (R₀ : ValuationChart (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b)) (A₀ : Subalgebra k Ω) (hH : StabilityHypotheses Z D J R₀ A₀)
    (t : Fin n) (ht : t ∈ J) (g : Ω ≃ₐ[k] Ω) (hG : IsIsometricExtensionOfFamily Z t g) (Q : ChartDynamics.Point Z) (hQ : D.E0 Q) :
    ∃ s₀ t', D.Gen Q s₀ ∧ D.Gen (mapByFamily Z false t Q) t' ∧ X.Psi t (mapByFamily Z false t Q).1 s₀ t' ∧
      ∀ Q' ∈ D.disc Q s₀, ∃ s, X.Psi t (mapByFamily Z false t Q').1 s t' ∧ s₀ - s ∈ D.tiny := by
  obtain ⟨hLev, -, -, -, hE0, -, hGen, -, -, htiny, -, -, -, -, hGa, hp, hch, -⟩ := id hH
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : CharP Ω p := charP_of_injective_algebraMap (algebraMap k Ω).injective p
  have hQl : Q.1 ∈ X.Lev 6 := by
    have := D.E0_lev Q hQ; rw [hLev] at this; exact this.1
  rw [hE0] at hQ
  obtain ⟨j, hj, hja, hj1, hj2⟩ := hQ
  obtain ⟨eQ, -, eφ⟩ := eq_mapByAut_identityPoint_and_mapByFamily hP1 hLF Z hGa t g hG Q j hj hj1 hj2 hQl
  have hi := hG.1
  have hg := hG.2.1
  have hi' : ∀ y, ‖g.symm y‖ = ‖y‖ := fun y => by
    have := hi (g.symm y); rw [AlgEquiv.apply_symm_apply] at this; exact this.symm
  have hGK : IsGaussTuple (normValuation Ω) K.val a 1 := isGaussTuple_mono (le_sup_left.trans le_sup_left) hGa
  obtain ⟨S₂, hS₂', hRa2, hpt, -, -⟩ := exists_localHenselization_subalgebra_identityPoint (X := X) hP1 hLF hGK
  have hg0 : ChartDynamics.IsGenericParam Z (ChartDynamics.identityPoint Z) (Y.s' / fun _ => Y.u) := hGI Z D J R₀ A₀ hH
  let τ' : Fin X.e → Ω := (Y.s' / fun _ => Y.u : Fin X.e → Ω)
  have hM : ‖(Matrix.of fun l j' => sourceCoeffTable X t id l j' X.D).det‖ = 1 := (X.ψ_lead t).2
  obtain ⟨σ, hσ⟩ : ∃ σ : Fin X.e → Ω, ∀ l, additiveSystemValue p (X.ψ t l) id σ τ' = 0 := by
    obtain ⟨σ, hσ⟩ := hSys X.e X.D (sourceCoeffTable X t id)
      (by intro h; rw [h, norm_zero] at hM; exact zero_ne_one hM) (fun l => -additiveSystemEval p X.D (targetCoeffTable X t id) τ' l)
    exact ⟨σ, fun l => (additiveSystemValue_eq_add_additiveSystemEval t id rfl σ τ' l).trans (by rw [hσ l, neg_add_cancel])⟩
  have hgσ : ChartDynamics.IsGenericParam Z (mapByAut Z g (ChartDynamics.identityPoint Z)) σ := (hGS Z D J R₀ A₀ hH t ht g hG σ τ' hσ).2 hg0
  let s₀ : Fin X.e → Ω := fun i => (g.symm.trans j) (σ i)
  let t' : Fin X.e → Ω := fun i => (g.symm.trans j) (τ' i)
  have hgs : ChartDynamics.IsGenericParam Z Q s₀ := by
    have h1 := isGenericParam_map_aut Z g.symm hi' _ _ hgσ
    rw [mapByAut_symm_mapByAut] at h1
    rw [eQ]; exact isGenericParam_map_aut Z j hj _ _ h1
  have hgt : ChartDynamics.IsGenericParam Z (mapByFamily Z false t Q) t' := by
    rw [eφ]; exact isGenericParam_map_aut Z (g.symm.trans j) (fun z => by rw [AlgEquiv.trans_apply, hj, hi']) _ _ hg0
  have hmem1 : ∀ l j' i, (X.ψ t l j').coeff i ∈ adjoinTuple K a := fun l j' i => mem_adjoinTuple_of_mem_centerSubalgebraAdjoin X.C₂ _ (X.ψ_mem t l j' i).1
  have hagree := symm_apply_eq_toAlgEquiv_symm_of_mem_adjoinTuple t g hi hg
  have hmem2 : ∀ l j' i, (FF t).g.symm ((X.ψ t l j').coeff i) ∈ S₂ := fun l j' i => by
    rw [← SetLike.mem_coe, hS₂']; exact (X.ψ_mem t l j' i).2
  let c₀ : Ω → Ω := fun z => j ((FF t).g.symm z)
  have hc₀ : c₀ 0 = 0 := by show j ((FF t).g.symm 0) = 0; rw [map_zero, map_zero]
  have hzero : ∀ l, additiveSystemValue p (X.ψ t l) c₀ s₀ t' = 0 := by
    intro l
    have e1 : additiveSystemValue p (X.ψ t l) c₀ s₀ t' =
        additiveSystemValue p (X.ψ t l) (fun z => (g.symm.trans j) (id z)) s₀ t' :=
      additiveSystemValue_congr _ _ _ (fun j' i => by
        exact congrArg j (hagree _ (hmem1 l j' i)).symm) _ _
    rw [e1]
    exact (additiveSystemValue_map (p := p) (g.symm.trans j) (X.ψ t l) id σ τ').trans (by rw [hσ l, map_zero])
  have hπ := isCentredPoint_comp_of_norm_eq hpt j hj
  have hPe : ((j : Ω →ₐ[k] Ω).comp S₂.val).comp (Subalgebra.inclusion hRa2) = Q.1 := AlgHom.ext fun f => by
    rw [AlgHom.comp_apply, AlgHom.comp_apply, Subalgebra.val_apply, Subalgebra.coe_inclusion, hj1 f,
      AlgEquiv.coe_toAlgHom]
  refine ⟨s₀, t', by rw [hGen]; exact hgs, by rw [hGen]; exact hgt, ?_, ?_⟩
  · have := (X.psi_def S₂ hRa2 hS₂' _ hπ t s₀ t' (fun z => j z) (fun f => rfl)).2 hzero
    rw [hPe] at this; exact this
  · intro Q' hQ'
    rw [eQ] at hQ'
    obtain ⟨π', hπ', hcomp, hcl⟩ :=
      hPN Z D J R₀ A₀ hH S₂ hRa2 hS₂' j hj hja s₀ (by rw [← eQ]; exact hgs) Q' hQ'
    let c₁ : Ω → Ω := fun z => extendByZero π' ((FF t).g.symm z)
    have hc₁ : c₁ 0 = 0 := by show extendByZero π' ((FF t).g.symm 0) = 0; rw [map_zero, extendByZero_zero]
    have hA : ∀ l j' i, ‖sourceCoeffTable X t c₁ l j' i‖ ≤ 1 := fun l j' i => by
      show ‖extendByZero π' _‖ ≤ 1
      rw [extendByZero_coe π' ⟨_, hmem2 l _ i⟩]; exact (hπ'.1 _).1
    have hAA : ∀ l j' i, ‖sourceCoeffTable X t c₁ l j' i - sourceCoeffTable X t c₀ l j' i‖ < 1 := fun l j' i => by
      show ‖extendByZero π' _ - j _‖ < 1
      rw [extendByZero_coe π' ⟨_, hmem2 l _ i⟩]; exact hcl _
    have hBB : ∀ l j' i, ‖targetCoeffTable X t c₁ l j' i - targetCoeffTable X t c₀ l j' i‖ < 1 := fun l j' i => by
      show ‖extendByZero π' _ - j _‖ < 1
      rw [extendByZero_coe π' ⟨_, hmem2 l _ i⟩]; exact hcl _
    have hdet : ‖(Matrix.of fun l j' => sourceCoeffTable X t c₁ l j' X.D).det‖ = 1 := by
      let M0 : Matrix (Fin X.e) (Fin X.e) Ω := Matrix.of fun l j' => (X.ψ t l (Sum.inl j')).coeff X.D
      let Ms : Matrix (Fin X.e) (Fin X.e) S₂ := Matrix.of fun l j' => ⟨(FF t).g.symm (M0 l j'), hmem2 l _ X.D⟩
      have e1 : (Matrix.of fun l j' => sourceCoeffTable X t c₁ l j' X.D) = (π' : S₂ →+* Ω).mapMatrix Ms := by
        ext l j'
        show extendByZero π' ((FF t).g.symm (M0 l j')) = π' (Ms l j')
        exact extendByZero_coe π' (Ms l j')
      have e2 : ((Ms.det : S₂) : Ω) = (FF t).g.symm M0.det := by
        have h1 := RingHom.map_det (S₂.val : S₂ →+* Ω) Ms
        have h2 := RingHom.map_det ((FF t).g.symm : Ω →+* Ω) M0
        have h2' : (FF t).g.symm M0.det = (((FF t).g.symm : Ω →+* Ω).mapMatrix M0).det := h2
        rw [show ((Ms.det : S₂) : Ω) = (S₂.val : S₂ →+* Ω) Ms.det from rfl, h1, h2']
        congr 1
      have hiso : ‖(FF t).g.symm M0.det‖ = ‖M0.det‖ := by
        have := (FF t).iso ((FF t).g.symm M0.det); rw [AlgEquiv.apply_symm_apply] at this; exact this.symm
      rw [e1, ← RingHom.map_det]
      exact norm_apply_eq_one_of_isCentredPoint hπ' (inv_mem_localHenselization_of_norm_eq_one hP1 hLF hGK S₂ hS₂') Ms.det (by rw [e2, hiso]; exact (X.ψ_lead t).2)
    have h₀ : ∀ l, additiveSystemEval p X.D (sourceCoeffTable X t c₀) s₀ l + additiveSystemEval p X.D (targetCoeffTable X t c₀) t' l = 0 := fun l =>
      (additiveSystemValue_eq_add_additiveSystemEval t c₀ hc₀ s₀ t' l).symm.trans (hzero l)
    obtain ⟨s, hs, hsc⟩ := exists_solution_near_of_coeffs_near p X.D hSys _ _ _ _ hA hdet hAA hBB one_lt_inv_gaussRadius t' s₀
      (norm_le_inv_gaussRadius_of_isGenericParam Z _ _ hgt) (norm_le_inv_gaussRadius_of_isGenericParam Z _ _ hgs) h₀
    refine ⟨s, ?_, ?_⟩
    · have := (X.psi_def S₂ hRa2 hS₂' π' hπ' t s t' (extendByZero π') (fun f => extendByZero_coe π' f)).2
        (fun l => (additiveSystemValue_eq_add_additiveSystemEval t c₁ hc₁ s t' l).trans (hs l))
      rw [hcomp] at this; exact this
    · rw [htiny]; intro i; exact nnnorm_mul_gaussRadius_lt_one _ (hsc i)

end AdditiveSystems
end FamilyEquivariance
end StableToricRefinement
end Desingularization.LogResolution.PushedBall
