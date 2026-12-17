import Desingularization.SemistableReduction.StableCharts.ComapEvalZeroFirstNorm
open scoped NNReal
open Polynomial
universe u
namespace Desingularization.SemistableReduction.FormalFlows.CenterSubalgebraRegularity
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.Charts

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
variable {r : ℕ} {κ : Type} [Fintype κ]

theorem ringKrullDim_centerSubalgebra_adjoin_insert_eq (x : Fin r → Ω) (u : κ → Ω) (θ : Ω) (G : (MvPolynomial (Fin r ⊕ κ) k)[X])
    (hDfg : (Algebra.adjoin k (insert θ (Set.range (Sum.elim x u)))).FG)
    (hD1 : ∀ f ∈ Algebra.adjoin k (insert θ (Set.range (Sum.elim x u))), w f ≤ 1)
    (hind : AlgebraicIndependent k (Sum.elim x u)) (hGm : G.Monic)
    (hroot : (G.map (MvPolynomial.aeval (Sum.elim x u)).toRingHom).eval θ = 0)
    (hx : ∀ i, w (x i) < 1) (hS : ∀ f ∈ Algebra.adjoin k (Set.range u), w f ≤ 1)
    {d : ℕ} (z : Fin d → Ω) (hzm : ∀ j, z j ∈ localizationAtCenterSubalgebra w (Algebra.adjoin k (Set.range u)) ∧ w (z j) < 1)
    (hd : (d : ℕ∞) = (smallValueIdeal w u hS).height)
    (hmax : ∀ f ∈ localizationAtCenterSubalgebra w (Algebra.adjoin k (insert θ (Set.range (Sum.elim x u)))), w f < 1 →
      MemIdealSpan (localizationAtCenterSubalgebra w (Algebra.adjoin k (insert θ (Set.range (Sum.elim x u))))) (Sum.elim x z) f) :
    ringKrullDim (localizationAtCenterSubalgebra w (Algebra.adjoin k (insert θ (Set.range (Sum.elim x u))))) = (r + d : ℕ) := by
  classical
  set P := Algebra.adjoin k (Set.range (Sum.elim x u)) with hPdef
  set D := Algebra.adjoin k (insert θ (Set.range (Sum.elim x u))) with hDdef
  set R := localizationAtCenterSubalgebra w D with hRdef
  have hPLeD : P ≤ D := adjoin_range_le_adjoin_insert x u θ
  have hP1 : ∀ f ∈ P, w f ≤ 1 := fun f hf => hD1 f (hPLeD hf)
  haveI : IsLocalRing R := isLocalRing_centerSubalgebra hD1
  letI : Algebra D R := (Subalgebra.inclusion (le_localizationAtCenterSubalgebra (w := w) D)).toRingHom.toAlgebra
  have hinjD : Function.Injective (algebraMap D R) := Subalgebra.inclusion_injective _
  set n := (IsLocalRing.maximalIdeal R).comap (algebraMap D R) with hn
  have hlocD : IsLocalization.AtPrime R n := isLocalization_centerSubalgebra_atPrime hD1 (fun f hf => ⟨⟨f, hf⟩, rfl⟩) hinjD
  have hDfin : Algebra.FiniteType k D := (Subalgebra.fg_iff_finiteType D).1 hDfg
  haveI : IsNoetherianRing D := Algebra.FiniteType.isNoetherianRing k D
  haveI : IsNoetherianRing R := IsLocalization.isNoetherianRing n.primeCompl R inferInstance
  have hdimn : ringKrullDim R = n.height := IsLocalization.AtPrime.ringKrullDim_eq_height n R
  have hu : ∀ i, Sum.elim x z i ∈ R ∧ w (Sum.elim x z i) < 1 := by
    rintro (i | j)
    · exact ⟨le_localizationAtCenterSubalgebra D (hPLeD (left_mem_adjoin_range_sumElim x u i)), hx i⟩
    · exact ⟨localizationAtCenterSubalgebra_mono ((adjoin_range_le_adjoin_range_sumElim x u).trans hPLeD) (hzm j).1, (hzm j).2⟩
  have hmspan : IsLocalRing.maximalIdeal R =
      Ideal.span (Set.range fun i => (⟨Sum.elim x z i, (hu i).1⟩ : R)) := by
    apply le_antisymm
    · intro f hf
      rw [mem_maximalIdeal_centerSubalgebra_iff hD1] at hf
      exact (memIdealSpan_iff_mem_span (fun i => (hu i).1) f).1 (hmax f f.2 hf)
    · rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      exact (mem_maximalIdeal_centerSubalgebra_iff hD1 _).2 (hu i).2
  have hup : ringKrullDim R ≤ (r + d : ℕ) := by
    have h1 := ringKrullDim_le_spanFinrank_maximalIdeal R
    rw [hmspan] at h1
    have h2 := Submodule.spanFinrank_span_le_ncard_of_finite (R := R)
      (Set.finite_range fun i => (⟨Sum.elim x z i, (hu i).1⟩ : R))
    have h3 : (Set.range fun i => (⟨Sum.elim x z i, (hu i).1⟩ : R)).ncard ≤ r + d := by
      rw [← Set.image_univ, ← Finset.coe_univ, ← Finset.coe_image, Set.ncard_coe_finset]
      exact Finset.card_image_le.trans (by simp)
    refine h1.trans ?_
    exact_mod_cast h2.trans h3
  let t' : Fin r ⊕ κ → D := fun i =>
    ⟨Sum.elim x u i, Algebra.subset_adjoin (Set.mem_insert_of_mem _ ⟨i, rfl⟩)⟩
  letI : Algebra (MvPolynomial (Fin r ⊕ κ) k) D := (MvPolynomial.aeval (R := k) t').toRingHom.toAlgebra
  have halc : ∀ F, ((algebraMap (MvPolynomial (Fin r ⊕ κ) k) D F : D) : Ω) =
      MvPolynomial.aeval (Sum.elim x u) F := fun F => RegularChartDimension.coe_aeval_mk D _ _ F
  have hinjA : Function.Injective (algebraMap (MvPolynomial (Fin r ⊕ κ) k) D) := by
    intro F G' h
    have := congrArg (fun g : D => (g : Ω)) h
    simp only [halc] at this
    exact hind this
  haveI : FaithfulSMul (MvPolynomial (Fin r ⊕ κ) k) D := (faithfulSMul_iff_algebraMap_injective _ _).2 hinjA
  have hθD : θ ∈ D := Algebra.subset_adjoin (Set.mem_insert _ _)
  haveI : Algebra.IsIntegral (MvPolynomial (Fin r ⊕ κ) k) D :=
    ⟨fun a => RegularChartDimension.isIntegral_mvPolynomial_of_mem_adjoin D (Sum.elim x u) (fun i => (t' i).2) (fun F => rfl) θ hθD G hGm hroot
      a a.2 a.2⟩
  set p := n.comap (algebraMap (MvPolynomial (Fin r ⊕ κ) k) D) with hp
  haveI : n.LiesOver p := ⟨rfl⟩
  have hgd := Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown p n
  have hnp : p.height ≤ n.height := by rw [hgd]; exact le_self_add
  have hp_ge : (smallValueIdeal w u hS).comap (evalZeroFirst k r κ) ≤ p := by
    intro F hF
    rw [hp, Ideal.mem_comap, hn, Ideal.mem_comap, mem_maximalIdeal_centerSubalgebra_iff hD1]
    change w ((algebraMap (MvPolynomial (Fin r ⊕ κ) k) D F : D) : Ω) < 1
    rw [halc]; exact lt_one_of_mem_comap_evalZeroFirst x u hx hP1 hS F hF
  haveI := smallValueIdeal_isPrime u hS
  have hc := height_add_le_height_comap_evalZeroFirst (k := k) (r := r) (smallValueIdeal w u hS)
  have hpd : ((r + d : ℕ) : ℕ∞) ≤ n.height := by
    push_cast; rw [add_comm, hd]; exact (hc.trans (Ideal.height_mono hp_ge)).trans hnp
  have hlow : ((r + d : ℕ) : WithBot ℕ∞) ≤ ringKrullDim R := by
    rw [hdimn]; exact_mod_cast hpd
  exact le_antisymm hup hlow

end Desingularization.SemistableReduction.FormalFlows.CenterSubalgebraRegularity
