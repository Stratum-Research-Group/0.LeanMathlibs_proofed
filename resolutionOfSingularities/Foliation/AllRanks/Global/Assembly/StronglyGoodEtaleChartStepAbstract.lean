import Foliation.AllRanks.Global.Assembly.ChartRingSideOfEtaleChart
import Foliation.AllRanks.Global.Assembly.TangentSGOffBoundary
import Foliation.Curves.GaloisCharts.GoodDerivationFlatEtale

universe u

set_option linter.style.haveILetI false
set_option synthInstance.maxHeartbeats 400000

namespace Foliation.AllRanks.Global.Assembly

open IsLocalRing Statement.RationalCharts Statement

variable {k E : Type u} [Field k] [CharZero k] [Field E] [Algebra k E]

set_option maxHeartbeats 4000000 in
theorem isStronglyGood_localization_of_chart (K : IntermediateField k E) [Algebra.IsAlgebraic K E]
    (F : Submodule K (Derivation k K K)) (A : Subalgebra k K) {n : ℕ} (x : Fin n → K)
    (hx : Algebra.adjoin k (Set.range x) = A) (hfr : ∀ z : K, ∃ a ∈ A, ∃ b ∈ A, b ≠ 0 ∧ z = a / b)
    (O : Subalgebra k K) (hAO : A ≤ O) (hO : ∀ z ∈ O, ∃ a ∈ A, ∃ b ∈ A, b ≠ 0 ∧ b⁻¹ ∈ O ∧ z = a / b)
    [IsLocalRing O] (hGG : IsFreeStronglyGoodAtSubring F O)
    (C : Subalgebra k E) (hCfg : C.FG) (hAC : ∀ a ∈ A, ((a : K) : E) ∈ C) (p : Ideal C) [p.IsPrime]
    [Algebra O (Localization.AtPrime p)] [IsScalarTower k O (Localization.AtPrime p)]
    [IsLocalHom (algebraMap O (Localization.AtPrime p))] [Module.Flat O (Localization.AtPrime p)]
    [Algebra.FormallyEtale O (Localization.AtPrime p)]
    (hcomp : ∀ (a : K) (ha : a ∈ A), algebraMap O (Localization.AtPrime p) ⟨a, hAO ha⟩ =
      algebraMap C (Localization.AtPrime p) ⟨(a : E), hAC a ha⟩)
    (hres : ∀ y : Localization.AtPrime p, ∃ z : O,
      y - algebraMap O (Localization.AtPrime p) z ∈ maximalIdeal (Localization.AtPrime p))
    (hm : ∀ y ∈ maximalIdeal (Localization.AtPrime p),
      y ∈ (maximalIdeal O).map (algebraMap O (Localization.AtPrime p)))
    (hm2 : ∀ z : O, algebraMap O (Localization.AtPrime p) z ∈ maximalIdeal (Localization.AtPrime p) ^ 2 →
      z ∈ maximalIdeal O ^ 2) :
    IsStronglyGood (localizeDerivationModule (logFoliationOn K F C (Fin.elim0 : Fin 0 → C)) p) := by
  classical
  letI : SMul O (Localization.AtPrime p) := Algebra.toSMul
  letI : Module O (Localization.AtPrime p) := Algebra.toModule
  obtain ⟨_, hfree, hfin, hSG⟩ := hGG
  haveI := hfree
  haveI := hfin
  let bs := Module.Free.chooseBasis O (foliationTangentSubmodule F O)
  let e : Module.Free.ChooseBasisIndex O (foliationTangentSubmodule F O) → Derivation k O O := fun l => (bs l : Derivation k O O)
  have he : ∀ l, e l ∈ foliationTangentSubmodule F O := fun l => (bs l).2
  have hsp : ∀ X ∈ foliationTangentSubmodule F O, ∃ c : Module.Free.ChooseBasisIndex O (foliationTangentSubmodule F O) → O, X = ∑ l, c l • e l := exists_coeffs_of_basis _ bs
  have hun : ∀ c : Module.Free.ChooseBasisIndex O (foliationTangentSubmodule F O) → O, ∑ l, c l • e l = 0 → ∀ l, c l = 0 := basis_coeffs_eq_zero _ bs
  have he2 : ∀ l, ∃ D ∈ F, ∀ a : O, ((e l a : O) : K) = D a := fun l => he l
  choose D hDF hDe using he2
  have hxA : ∀ i, x i ∈ A := fun i => hx ▸ Algebra.subset_adjoin ⟨i, rfl⟩
  obtain ⟨xO, hxO⟩ : ∃ xO : Fin n → O, ∀ i, (xO i : K) = x i := ⟨fun i => ⟨x i, hAO (hxA i)⟩, fun i => rfl⟩
  have hM : ∀ i l, ((e l (xO i) : O) : K) = D l (x i) := fun i l => by rw [hDe, hxO]
  obtain ⟨G, hG⟩ := exists_dual_of_linearIndependent_derivations F A O hAO x hx hO e D hDF hDe hfr hun
  obtain ⟨Δ, hΔA, hΔ0, hΔG⟩ := exists_common_denominator A hfr Finset.univ (fun q : _ × Fin n => G q.1 q.2)
  obtain ⟨ΔO, hΔO⟩ : ∃ ΔO : O, (ΔO : K) = Δ := ⟨⟨Δ, hAO hΔA⟩, rfl⟩
  have hΔG2 : ∀ l i, ∃ g : O, (g : K) = Δ * G l i := fun l i =>
    ⟨⟨Δ * G l i, hAO (hΔG (l, i) (Finset.mem_univ _))⟩, rfl⟩
  choose ΔG hΔGc using hΔG2
  have hsat := saturated_localRing_of_generators F A O hAO x hx hO e D hDF hDe hsp hun xO hxO ΔO (by rw [hΔO]; exact hΔ0)
  have hΔE : ((Δ : K) : E) ≠ 0 := fun h => hΔ0 (Subtype.ext h)

  let em := localizationEmbedding C p
  have hemC : ∀ c : C, em (algebraMap C (Localization.AtPrime p) c) = (c : E) := localizationEmbedding_algebraMap C p
  have heminj : Function.Injective em := localizationEmbedding_injective C p
  have hemO : ∀ z : O, em (algebraMap O (Localization.AtPrime p) z) = ((z : K) : E) := by
    intro z
    obtain ⟨a, ha, b, hb, hb0, -, hz⟩ := hO z z.2
    have hzb : z * (⟨b, hAO hb⟩ : O) = ⟨a, hAO ha⟩ := Subtype.ext (by
      change (z : K) * b = a
      rw [hz]; field_simp)
    have h1 := congrArg (fun y => em (algebraMap O (Localization.AtPrime p) y)) hzb
    simp only [map_mul, hcomp a ha, hcomp b hb, hemC] at h1
    have hbE : ((b : K) : E) ≠ 0 := fun h => hb0 (Subtype.ext h)
    rw [hz, IntermediateField.coe_div, eq_div_iff hbE]
    exact h1

  have hθex : ∀ l, ∃ θ : Derivation k E E, ∀ a : K, θ (a : E) = ((D l a : K) : E) := fun l => by
    obtain ⟨θ, hθ⟩ := CodimOne.PowerSeries.exists_derivation_extend_of_isAlgebraic K ((Algebra.linearMap K E).compDer (D l))
    exact ⟨θ, fun a => hθ a⟩
  choose θE hθE using hθex
  have hθFE : ∀ l, θE l ∈ extendedFoliation K F := fun l => Submodule.subset_span ⟨D l, hDF l, hθE l⟩
  have huniq : ∀ D1 D2 : Derivation k (Localization.AtPrime p) (Localization.AtPrime p),
      (∀ s : O, D1 (algebraMap O (Localization.AtPrime p) s) = D2 (algebraMap O (Localization.AtPrime p) s)) → D1 = D2 := fun D1 D2 h =>
    Curves.GaloisCharts.derivation_ext_of_formallyUnramified (R := k) (S := O) (T := (Localization.AtPrime p)) (M := (Localization.AtPrime p)) D1 D2 h

  have hex : ∀ l, ∃ e' : Derivation k (Localization.AtPrime p) (Localization.AtPrime p), ∀ y, θE l (em y) = em (e' y) := by
    intro l
    letI : Algebra (Localization.AtPrime p) E := em.toRingHom.toAlgebra
    haveI : IsScalarTower O (Localization.AtPrime p) E := IsScalarTower.of_algebraMap_eq fun z => (hemO z).symm
    haveI : IsScalarTower k (Localization.AtPrime p) E := IsScalarTower.of_algebraMap_eq fun c => (em.commutes c).symm
    obtain ⟨V, hV⟩ := Curves.GaloisCharts.derivation_mem_range_of_formallyEtale (k := k) (S := O) (R := (Localization.AtPrime p)) (M := E)
      (e l) ((θE l).compAlgebraMap (Localization.AtPrime p)) (fun s => by
        change θE l (em (algebraMap O _ s)) = algebraMap O E (e l s)
        rw [hemO, hθE, ← hDe]
        rfl)
    exact ⟨V, fun y => hV y⟩
  choose e' hkey using hex
  have hext : ∀ l (a : O), e' l (algebraMap O (Localization.AtPrime p) a) = algebraMap O (Localization.AtPrime p) (e l a) := fun l a => heminj (by
    rw [← hkey]
    simp only [hemO]
    rw [hθE, hDe])
  have he' : ∀ l, e' l ∈ localizeDerivationModule (logFoliationOn K F C (Fin.elim0 : Fin 0 → C)) p := fun l =>
    mem_localizeDerivationModule_of_restrict K F C hCfg (Fin.elim0 : Fin 0 → C) p (fun l => Fin.elim0 l) (e' l) (θE l) (hθFE l) (hkey l)

  have hGE : ∀ (w : Module.Free.ChooseBasisIndex O (foliationTangentSubmodule F O) → E) l,
      ∑ i, ((G l i : K) : E) * ∑ l', w l' * ((D l' (x i) : K) : E) = w l := by
    intro w l
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have h3 : ∀ l', ∑ i, ((G l i : K) : E) * (w l' * ((D l' (x i) : K) : E)) =
        ((∑ i, D l' (x i) * G l i : K) : E) * w l' := by
      intro l'
      push_cast
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by ring
    simp only [h3, hG]
    rw [Finset.sum_eq_single l (fun b _ hb => by simp [hb]) (by simp)]
    simp
  have hun' : ∀ c : Module.Free.ChooseBasisIndex O (foliationTangentSubmodule F O) → (Localization.AtPrime p), ∑ l, c l • e' l = 0 → ∀ l, c l = 0 := by
    intro c hc
    have h1 : ∀ i, ∑ l, em (c l) * ((D l (x i) : K) : E) = 0 := by
      intro i
      have h := congrArg (fun d : Derivation k (Localization.AtPrime p) (Localization.AtPrime p) => em (d (algebraMap O (Localization.AtPrime p) (xO i)))) hc
      simp only [derivation_sum_smul_apply_of_module, smul_eq_mul, map_sum, map_mul, hext, hemO, hM,
        Derivation.zero_apply, map_zero] at h
      exact h
    intro l
    apply heminj
    rw [map_zero, ← hGE (fun l' => em (c l')) l]
    simp [h1]
  have hFE : ∀ η ∈ extendedFoliation K F, ∃ y : Module.Free.ChooseBasisIndex O (foliationTangentSubmodule F O) → E, ∀ z : O, η ((z : K) : E) = ∑ l, y l * ((D l z : K) : E) := by
    intro η hη
    induction hη using Submodule.span_induction with
    | mem θ hθ =>
      obtain ⟨D', hD'F, hD'⟩ := hθ
      obtain ⟨a, ha⟩ := foliation_span_of_generators F A O hAO x hx hO e D hDF hDe hfr hsp D' hD'F
      exact ⟨fun l => ((a l : K) : E), fun z => by rw [hD' z, ha z]; push_cast; rfl⟩
    | zero => exact ⟨0, fun z => by simp⟩
    | add η1 η2 _ _ h1 h2 =>
      obtain ⟨y1, hy1⟩ := h1
      obtain ⟨y2, hy2⟩ := h2
      exact ⟨y1 + y2, fun z => by rw [Derivation.add_apply, hy1, hy2, ← Finset.sum_add_distrib]; simp [add_mul]⟩
    | smul r η _ h =>
      obtain ⟨y, hy⟩ := h
      exact ⟨fun l => r * y l, fun z => by rw [Derivation.smul_apply, hy, smul_eq_mul, Finset.mul_sum]; simp [mul_assoc]⟩
  have hsp' : ∀ X ∈ localizeDerivationModule (logFoliationOn K F C (Fin.elim0 : Fin 0 → C)) p, ∃ c : Module.Free.ChooseBasisIndex O (foliationTangentSubmodule F O) → (Localization.AtPrime p), X = ∑ l, c l • e' l := by
    intro X hX
    obtain ⟨η, hηFE, hηX⟩ := exists_restrict_of_mem_localizeDerivationModule K F C (Fin.elim0 : Fin 0 → C) p X hX
    obtain ⟨y, hy⟩ := hFE η hηFE
    have hηX' : ∀ w, η (em w) = em (X w) := hηX
    have hv : ∀ i, em (X (algebraMap O (Localization.AtPrime p) (xO i))) = ∑ l, y l * ((D l (x i) : K) : E) := by
      intro i
      rw [← hηX' (algebraMap O _ (xO i)), hemO (xO i), hy (xO i), hxO i]
    obtain ⟨γ, hγdef⟩ : ∃ γ : Module.Free.ChooseBasisIndex O (foliationTangentSubmodule F O) → (Localization.AtPrime p),
        γ = fun l => ∑ i, algebraMap O (Localization.AtPrime p) (ΔG l i) * X (algebraMap O (Localization.AtPrime p) (xO i)) := ⟨_, rfl⟩
    have hγ : ∀ l, em (γ l) = ((Δ : K) : E) * y l := by
      intro l
      rw [hγdef]
      simp only [map_sum, map_mul, hemO, hΔGc, hv]
      rw [← hGE y l, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      push_cast
      ring
    have hrel : ∀ i, ∑ l, algebraMap O (Localization.AtPrime p) (e l (xO i)) * γ l =
        algebraMap O (Localization.AtPrime p) ΔO * X (algebraMap O (Localization.AtPrime p) (xO i)) := by
      intro i
      apply heminj
      simp only [map_sum, map_mul, hemO, hγ, hv, hM, hΔO]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by ring
    obtain ⟨c, hc⟩ := saturated_of_flat (fun i l => e l (xO i)) ΔO hsat γ
      (fun i => X (algebraMap O (Localization.AtPrime p) (xO i))) hrel
    have hcy : ∀ l, em (c l) = y l := by
      intro l
      have h := congrArg em (hc l)
      rw [hγ, map_mul, hemO, hΔO] at h
      exact (mul_left_cancel₀ hΔE h).symm
    refine ⟨c, huniq X (∑ l, c l • e' l) fun s => heminj ?_⟩
    have h1 : em (X (algebraMap O (Localization.AtPrime p) s)) = ∑ l, y l * ((D l s : K) : E) := by
      rw [← hηX' (algebraMap O _ s), hemO s, hy s]
    have h2 : em ((∑ l, c l • e' l) (algebraMap O (Localization.AtPrime p) s)) = ∑ l, y l * ((D l s : K) : E) := by
      rw [derivation_sum_smul_apply_of_module, map_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [smul_eq_mul, map_mul, hext l s, hemO (e l s), hDe l s, hcy l]
    exact h1.trans h2.symm
  exact isStronglyGood_of_local_map (k := k) (O := O) (O' := Localization.AtPrime p) hres hm hm2 (foliationTangentSubmodule F O)
    (localizeDerivationModule (logFoliationOn K F C (Fin.elim0 : Fin 0 → C)) p) e he hsp hun e' he' hext hsp' hun' hSG

end Foliation.AllRanks.Global.Assembly
