import Desingularization.SemistableReduction.StableCharts.IdentityPointProductChart
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
namespace StableToricRefinement
namespace AutomorphismPoints
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA} {Y : PushedValuation X}

theorem comp_inclusion_trans {B₁ B₂ B₃ : Subalgebra k Ω} (h12 : B₁ ≤ B₂) (h23 : B₂ ≤ B₃) (π : B₃ →ₐ[k] Ω) :
    π.comp (Subalgebra.inclusion (h12.trans h23)) = (π.comp (Subalgebra.inclusion h23)).comp (Subalgebra.inclusion h12) :=
  AlgHom.ext fun _ => rfl

theorem ballNormTransfer_of_isTorusWithMultipliers [CompleteSpace Ω] [IsAlgClosed Ω] (hw : ∀ c : k, c ≠ 0 → ‖algebraMap k Ω c‖ = 1)
    (hP1 : ExistsProductChart k Ω) (hLF : ChartHenselizationClosed k Ω (normValuation Ω)) (hPointsExtend : PointsExtendToHenselization k Ω) (Z : LaterGaussExtension Y)
    (D : Desingularization.HenselianFunctions.TranslationDynamics (TowerExtensions.Point Z) (Fin X.e → Ω))
    (hL : D.Lev = TowerExtensions.levelSet Z) (hT : D.Θ = TowerExtensions.actParameter Z true) (hTi : D.Θi = TowerExtensions.actParameter Z false) (hE0 : D.E0 = TowerExtensions.IsConjugateOfIdentity Z)
    (hE : D.E1 = TowerExtensions.IsConjugateOfLaterIdentity Z) (hGn : D.Gen = TowerExtensions.IsGenericParameter Z) (hb : D.b1 = TowerExtensions.SameUnitBall Z)
    (hsm : ∀ s, s ∈ D.small ↔ ∀ i, ‖s i‖₊ ≤ X.ρ)
    (hGa : IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val a 1)
    (R₀ : MonomialChart (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b)) (A₀ : Subalgebra k Ω) (hBI : TowerExtensions.UnitBallEq Z D R₀)
    (hA₀ : A₀ ≤ X.C₁.R ⊔ Algebra.adjoin k (Set.range (TowerExtensions.parameterAndGaussVariables Z)))
    (hMono : ∀ i, R₀.IsMonomial (X.C₂.x i)) (hC2 : (X.C₂.R : Set Ω) ⊆ R₀.R)
    (S S₀ : Subalgebra k Ω) (hS : (S : Set Ω) = localHenselization (normValuation Ω) (R₀.R ⊔ Algebra.adjoin k (Set.range a)))
    (hS₀ : (S₀ : Set Ω) = localHenselization (normValuation Ω) R₀.R)
    (hV : ∀ i, TowerExtensions.parameterAndGaussVariables Z i ∈ S₀) (hGI : TowerExtensions.IsGenericParameter Z (TowerExtensions.identityPoint Z) (Y.s' / fun _ => Y.u))
    (h : Ω ≃ₐ[k] Ω) (hh : ∀ z, ‖h z‖ = ‖z‖) (hhK : ∀ f ∈ K, h f = f) (hha : ∀ i, h (a i) = a i)
    (hhs0 : ∀ i, h (Y.s' i / Y.u) = Y.s' i / Y.u)
    (w : Fin (Z.m + 1) → productChartRing X.C₁ a) (hhv : ∀ i, h (TowerExtensions.parameterAndGaussVariables Z i) = TowerExtensions.parameterAndGaussVariables Z i * w i)
    (g₁ : Ω ≃ₐ[k] Ω) (hg₁ : IsTorusWithMultipliers Z w g₁) : BallNormTransfer R₀ A₀ S S₀ h := by
  intro π hπ
  set s₀ : Fin X.e → Ω := Y.s' / fun _ => Y.u with hs₀def
  have ha1 : ∀ i, ‖a i‖ ≤ 1 := fun i => by
    have : ‖a i‖₊ = 1 := hGa.1 i
    exact (congrArg NNReal.toReal this).le
  have hhs : ∀ i, h (s₀ i) = s₀ i := hhs0
  have hs : ∀ i, ‖s₀ i‖₊ ≤ X.ρ := (hsm s₀).1 (D.gen_small _ _ (hGn ▸ hGI))
  have hR0S₀ : R₀.R ≤ S₀ := fun f hf => by rw [← SetLike.mem_coe, hS₀]; exact mem_localHenselization_of_mem _ _ f hf
  have hSS : S₀ ≤ S := fun f hf => by
    rw [← SetLike.mem_coe, hS]; rw [← SetLike.mem_coe, hS₀] at hf; exact localHenselization_mono _ le_sup_left hf
  have hR0S : R₀.R ≤ S := hR0S₀.trans hSS
  have hC2' : X.C₂.R ≤ R₀.R := hC2
  have hR2S : productChartRing X.C₂ a ≤ S := by
    rintro _ ⟨g, hg, g', hg', h1, rfl⟩
    rw [← SetLike.mem_coe, hS]
    exact localizationAtCenter_subset_localHenselization _ _ ⟨g, sup_le_sup_right hC2' _ hg, g', sup_le_sup_right hC2' _ hg', h1, rfl⟩
  have hR1S : productChartRing X.C₁ a ≤ S := (productChartRing_first_le_second X).trans hR2S
  have hVS : ∀ i, TowerExtensions.parameterAndGaussVariables Z i ∈ S := fun i => hSS (hV i)
  let P : TowerExtensions.Point Z := (π.comp (Subalgebra.inclusion hR1S), fun i => π ⟨TowerExtensions.parameterAndGaussVariables Z i, hVS i⟩)
  have hP : P ∈ D.disc (TowerExtensions.identityPoint Z) s₀ := by
    rw [hBI S₀ hS₀ P]
    refine ⟨π.comp (Subalgebra.inclusion hSS), ⟨fun f => hπ.1 _, fun i f hf => hπ.2 i _ hf⟩,
      fun f z e => ?_, fun i f e => ?_, fun i z e => ?_⟩
    · show π (Subalgebra.inclusion hR1S f) = π (Subalgebra.inclusion hSS z)
      congr 1; exact Subtype.ext e
    · show ‖π (Subalgebra.inclusion hR1S f) - a i‖ < 1
      have := hπ.1 (Subalgebra.inclusion hR1S f)
      have e' : ((Subalgebra.inclusion hR1S f : S) : Ω) = a i := e
      rw [e'] at this
      exact this
    · show π ⟨TowerExtensions.parameterAndGaussVariables Z i, hVS i⟩ = π (Subalgebra.inclusion hSS z)
      congr 1; exact Subtype.ext e.symm
  have hid : IsRestrictionOfSecondChartPoint X (TowerExtensions.identityPoint Z).1 := isRestrictionOfSecondChartPoint_identityPoint hw Z ha1
  have hidL1 : (TowerExtensions.identityPoint Z).1 ∈ X.Lev 1 := pointLevel_subset_of_le X (by norm_num) (mem_pointLevel_six_of_isRestrictionOfSecondChartPoint X _ hid)
  have hE1 : TowerExtensions.IsConjugateOfLaterIdentity Z (TowerExtensions.actParameter Z true s₀ (TowerExtensions.identityPoint Z)) := by
    have := D.gen_E1 (TowerExtensions.identityPoint Z) s₀
      (by rw [hE0]; exact ⟨AlgEquiv.refl, fun z => rfl, fun i => rfl, fun f => rfl, fun i => rfl⟩)
      (by rw [hGn]; exact hGI)
    rw [hE, hT] at this; exact this
  have hT1 := torusAction_mem_disc hP1 hLF hPointsExtend Z D hL hT hTi hE hb w g₁ hg₁ s₀ hs (TowerExtensions.identityPoint Z) P hidL1 hE1 hP
  have htid : torusAction Z w (TowerExtensions.identityPoint Z) = autPoint Z h (TowerExtensions.identityPoint Z) := by
    refine Prod.ext ?_ (funext fun i => ?_)
    · show (TowerExtensions.identityPoint Z).1 = (h : Ω →ₐ[k] Ω).comp (TowerExtensions.identityPoint Z).1
      rw [identityPoint_eq_productChartRing_val, comp_val_productChartRing_of_fixes h hhK hha X.C₁]
    · show TowerExtensions.parameterAndGaussVariables Z i * (TowerExtensions.identityPoint Z).1 (w i) = h (TowerExtensions.parameterAndGaussVariables Z i)
      rw [hhv, identityPoint_eq_productChartRing_val, Subalgebra.coe_val]
  rw [htid] at hT1
  have hE1' : TowerExtensions.IsConjugateOfLaterIdentity Z (TowerExtensions.actParameter Z true s₀ (autPoint Z h (TowerExtensions.identityPoint Z))) := by
    rw [← autPoint_actParameter Z h hh true s₀ hs hhs _ hid]; exact isConjugateOfIdentity_autPoint Z h hh hha _ hE1
  have hPfrom : IsRestrictionOfSecondChartPoint X (torusAction Z w P).1 := by
    refine ⟨productChartRing_first_le_second X, π.comp (Subalgebra.inclusion hR2S), ⟨fun f => ⟨?_, fun hf => ?_⟩, fun i f hf => ?_⟩, ?_⟩
    · have e : π (Subalgebra.inclusion hR2S f) = (π (Subalgebra.inclusion hR2S f) - f) + f := by ring
      show ‖π (Subalgebra.inclusion hR2S f)‖ ≤ 1
      rw [e]
      have h1 : ‖π (Subalgebra.inclusion hR2S f) - f‖ < 1 := hπ.1 (Subalgebra.inclusion hR2S f)
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1.le (norm_le_one_of_mem_productChartRing hw X.C₂ ha1 f f.2))
    · have e : π (Subalgebra.inclusion hR2S f) = (π (Subalgebra.inclusion hR2S f) - f) + f := by ring
      show ‖π (Subalgebra.inclusion hR2S f)‖ < 1
      rw [e]
      have h1 : ‖π (Subalgebra.inclusion hR2S f) - f‖ < 1 := hπ.1 (Subalgebra.inclusion hR2S f)
      exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt h1 hf)
    · have := normValuation_map_of_isMonomial R₀ S hR0S π hπ (Subalgebra.inclusion hR2S f)
        (by show R₀.IsMonomial (f : Ω); rw [hf]; exact hMono i)
      show ‖π (Subalgebra.inclusion hR2S f)‖ = ‖X.C₂.x i‖
      have e2 : ((Subalgebra.inclusion hR2S f : S) : Ω) = X.C₂.x i := hf
      rw [e2] at this
      exact congrArg NNReal.toReal this
    · exact comp_inclusion_trans (productChartRing_first_le_second X) hR2S π
  have hback := autPoint_symm_mem_of_mem_autPoint Z D hL hT hTi hE hb h hh s₀ hs hhs (TowerExtensions.identityPoint Z) (torusAction Z w P) hid hPfrom hE1' hT1
  obtain ⟨π'', hb'', h1, -, h4⟩ := (hBI S₀ hS₀ _).1 hback
  refine ⟨π'', hb'', fun f hf f' f₀ e' e₀ => ?_⟩
  have hR1S₀ : X.C₁.R ≤ S₀ := (firstChart_localRing_le_secondChart X).trans (hC2'.trans hR0S₀)
  let T : Subalgebra k Ω :=
    { carrier := {x | ∃ (h0 : x ∈ S₀) (h1 : h x ∈ S), π ⟨h x, h1⟩ = h (π'' ⟨x, h0⟩)}
      mul_mem' := by
        rintro x y ⟨hx0, hx1, ex⟩ ⟨hy0, hy1, ey⟩
        refine ⟨mul_mem hx0 hy0, by rw [map_mul]; exact mul_mem hx1 hy1, ?_⟩
        have e1 : (⟨h (x * y), by rw [map_mul]; exact mul_mem hx1 hy1⟩ : S) = ⟨h x, hx1⟩ * ⟨h y, hy1⟩ :=
          Subtype.ext (map_mul h x y)
        have e2 : (⟨x * y, mul_mem hx0 hy0⟩ : S₀) = ⟨x, hx0⟩ * ⟨y, hy0⟩ := rfl
        rw [e1, e2, map_mul, map_mul, map_mul, ex, ey]
      add_mem' := by
        rintro x y ⟨hx0, hx1, ex⟩ ⟨hy0, hy1, ey⟩
        refine ⟨add_mem hx0 hy0, by rw [map_add]; exact add_mem hx1 hy1, ?_⟩
        have e1 : (⟨h (x + y), by rw [map_add]; exact add_mem hx1 hy1⟩ : S) = ⟨h x, hx1⟩ + ⟨h y, hy1⟩ :=
          Subtype.ext (map_add h x y)
        have e2 : (⟨x + y, add_mem hx0 hy0⟩ : S₀) = ⟨x, hx0⟩ + ⟨y, hy0⟩ := rfl
        rw [e1, e2, map_add, map_add, map_add, ex, ey]
      algebraMap_mem' := fun c => by
        refine ⟨S₀.algebraMap_mem c, by rw [AlgEquiv.commutes]; exact S.algebraMap_mem c, ?_⟩
        have e1 : (⟨h (algebraMap k Ω c), by rw [AlgEquiv.commutes]; exact S.algebraMap_mem c⟩ : S) =
            algebraMap k S c := Subtype.ext (AlgEquiv.commutes h c)
        have e2 : (⟨algebraMap k Ω c, S₀.algebraMap_mem c⟩ : S₀) = algebraMap k S₀ c := rfl
        rw [e1, e2, AlgHom.commutes, AlgHom.commutes, AlgEquiv.commutes] }
  have hBT : X.C₁.R ⊔ Algebra.adjoin k (Set.range (TowerExtensions.parameterAndGaussVariables Z)) ≤ T := by
    refine sup_le (fun x hx => ?_) (Algebra.adjoin_le ?_)
    · have hxK : h x = x := hhK x (mem_of_mem_localRing X.C₁ x hx)
      refine ⟨hR1S₀ hx, by rw [hxK]; exact hSS (hR1S₀ hx), ?_⟩
      have hx1 : x ∈ productChartRing X.C₁ a := le_centerSubalgebra _ (le_sup_left (a := X.C₁.R) hx)
      have := h1 ⟨x, hx1⟩ ⟨x, hR1S₀ hx⟩ rfl
      change h.symm (π (Subalgebra.inclusion hR1S ⟨x, hx1⟩)) = _ at this
      rw [← this, AlgEquiv.apply_symm_apply]
      congr 1; exact Subtype.ext hxK
    · rintro _ ⟨i, rfl⟩
      have hw1 : ((w i : productChartRing X.C₁ a) : Ω) ∈ S := hR1S (w i).2
      refine ⟨hV i, by rw [hhv]; exact mul_mem (hVS i) hw1, ?_⟩
      have := h4 i ⟨TowerExtensions.parameterAndGaussVariables Z i, hV i⟩ rfl
      change h.symm (π ⟨TowerExtensions.parameterAndGaussVariables Z i, hVS i⟩ * π (Subalgebra.inclusion hR1S (w i))) = _ at this
      rw [← this, AlgEquiv.apply_symm_apply, ← map_mul]
      congr 1; exact Subtype.ext (hhv i)
  obtain ⟨h0, h1', eq⟩ := hBT (hA₀ hf)
  have ef' : f' = ⟨h f, h1'⟩ := Subtype.ext e'
  have ef₀ : f₀ = ⟨f, h0⟩ := Subtype.ext e₀
  rw [ef', ef₀, eq, hh]

end
end AutomorphismPoints
end StableToricRefinement
end Desingularization.SemistableReduction.FormalFlows
