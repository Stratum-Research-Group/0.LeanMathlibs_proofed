import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.TranslationFamilyExistence
import Desingularization.LogResolution.ThickLocalUniformization.IsometricExtension
open IntermediateField Cardinal MvPolynomial
open scoped NNReal
universe u

namespace Desingularization.LogResolution.ThickLocalUniformization.TranslationFamilies
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.AbsorbingWords

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  {K : IntermediateField k Ω}

theorem isGaussTuple_mono {L : IntermediateField k Ω} (h : K ≤ L) {n : ℕ} {y : Fin n → Ω} {ry : Fin n → ℝ≥0}
    (hG : Desingularization.LogResolution.PushedBall.IsGaussTuple (normValuation Ω) L.val y ry) : Desingularization.LogResolution.PushedBall.IsGaussTuple (normValuation Ω) K.val y ry :=
  ⟨hG.1, fun F d => by
    have := hG.2 (F.map (inclusion h : K →+* L)) d
    rwa [coeff_map, eval₂_map] at this⟩

theorem isGaussTuple_append {n n' : ℕ} {y : Fin n → Ω} {ry : Fin n → ℝ≥0} {y' : Fin n' → Ω} {ry' : Fin n' → ℝ≥0}
    (h1 : Desingularization.LogResolution.PushedBall.IsGaussTuple (normValuation Ω) K.val y ry) (h2 : Desingularization.LogResolution.PushedBall.IsGaussTuple (normValuation Ω) (adjoinTuple K y).val y' ry') :
    Desingularization.LogResolution.PushedBall.IsGaussTuple (normValuation Ω) K.val (Fin.append y y') (Fin.append ry ry') := by
  classical
  refine ⟨fun i => Fin.addCases (fun i => by simpa using h1.1 i) (fun i => by simpa using h2.1 i) i, fun F D => ?_⟩
  have hL : adjoinTuple K y = adjoinTuple K y := rfl
  let l : (Fin (n + n') →₀ ℕ) → (Fin n →₀ ℕ) := fun d => Finsupp.equivFunOnFinite.symm fun i => d (Fin.castAdd n' i)
  let u : (Fin (n + n') →₀ ℕ) → (Fin n' →₀ ℕ) := fun d => Finsupp.equivFunOnFinite.symm fun i => d (Fin.natAdd n i)
  have inj : ∀ d, u d = u D → l d = l D → d = D := fun d e1 e2 => Finsupp.ext fun i =>
    Fin.addCases (fun i => congrArg (fun x => x i) e2) (fun i => congrArg (fun x => x i) e1) i
  let G : MvPolynomial (Fin n') (adjoinTuple K y) := ∑ d ∈ F.support, monomial (u d) (aevalTuple hL (monomial (l d) (F.coeff d)))
  let H : MvPolynomial (Fin n) K := ∑ d ∈ F.support, if u d = u D then monomial (l d) (F.coeff d) else 0
  have c1 : G.coeff (u D) = aevalTuple hL H := by
    simp only [G, H, coeff_sum, coeff_monomial, map_sum]
    exact Finset.sum_congr rfl fun d _ => by split_ifs <;> simp
  have c2 : H.coeff (l D) = F.coeff D := by
    simp only [H, coeff_sum]
    rw [Finset.sum_eq_single D]
    · simp
    · intro d _ hd
      split_ifs with h
      · rw [coeff_monomial, if_neg fun e => hd (inj d h e)]
      · rfl
    · intro hD; simp [notMem_support_iff.1 hD]
  have c3 : eval₂ ((adjoinTuple K y).val : adjoinTuple K y →+* Ω) y' G = eval₂ (K.val : K →+* Ω) (Fin.append y y') F := by
    rw [eval₂_sum, eval₂_eq' _ _ F]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [eval₂_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_add]
    have := coe_aevalTuple hL (monomial (l d) (F.coeff d))
    rw [eval₂_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)] at this
    rw [show ((adjoinTuple K y).val : adjoinTuple K y →+* Ω) (aevalTuple hL (monomial (l d) (F.coeff d))) = _ from this]
    simp [l, u, mul_assoc]
  have a1 := h1.2 H (l D)
  have a2 := h2.2 G (u D)
  rw [c2, ← coe_aevalTuple hL] at a1
  rw [c1, c3] at a2
  rw [Fin.prod_univ_add, ← mul_assoc]
  simp only [Fin.append_left, Fin.append_right]
  exact (mul_le_mul_left a1 _).trans a2

variable (p : ℕ) [Fact p.Prime] [CharP Ω p] (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω)) [PerfectField k]
  [CompleteSpace Ω]
include p hk

theorem exists_translationFamily {c : Cardinal.{u}} (hB : IsCardinalSaturated k Ω c) (g : Subfield Ω) (K₀ : IntermediateField k Ω) (hE : HasLocalMonomialization g (normValuation Ω) K₀)
    (hT : Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.IsThick (normValuation Ω) K₀) (C : ValuationChart (normValuation Ω) K₀) (hC : C.IsCenterOfFiniteType g) (j : Fin C.c) {jT : ℕ} (T : Fin jT → Ω) (rT : Fin jT → ℝ≥0)
    (hrT : ∀ i, 0 < rT i) (hGT : Desingularization.LogResolution.PushedBall.IsGaussTuple (normValuation Ω) K₀.val T rT) {N : ℕ} (a : Fin N → Ω) (j₀ : Fin N)
    (ha : Desingularization.LogResolution.PushedBall.IsGaussTuple (normValuation Ω) (adjoinTuple K₀ T).val a 1) (M : IntermediateField k Ω) (hM : adjoinTuple (adjoinTuple K₀ T) a ≤ M) (hMc : #M < c) :
    ∃ (u : Ω) (r : ℝ≥0), 0 < r ∧ r < 1 ∧ Desingularization.LogResolution.PushedBall.IsGaussTuple (normValuation Ω) M.val ![u] ![r] ∧ ∃ S : TranslationFamily g (adjoinTuple (adjoinTuple K₀ T) ![u]) a j₀,
      S.γ u = u ∧ (∀ i, S.γ (T i) = T i) ∧
      ∀ i, S.γ (C.coords i) = C.coords i + if i = Sum.inr (Sum.inl j) then u * a j₀ else 0 := by
  have hle : K₀ ≤ M := le_sup_left.trans (le_sup_left.trans hM)
  have hK : #K₀ < c := (mk_le_of_injective (inclusion_injective hle)).trans_lt hMc
  obtain ⟨r, hR⟩ := existsSeparatingRadius p hk c hB g K₀ hK hE hT C hC j
  obtain ⟨b, hb⟩ := hB.gauss M hMc 1 ![r] fun i => by rw [Subsingleton.elim i 0]; exact hR.1
  obtain ⟨u, rfl⟩ : ∃ u, b = ![u] := ⟨b 0, by funext i; rw [Subsingleton.elim i 0]; rfl⟩
  have app : ∀ {n n'} (y : Fin n → Ω) (y' : Fin n' → Ω), adjoinTuple (adjoinTuple K₀ y) y' = adjoinTuple K₀ (Fin.append y y') := fun y y' => by
    unfold adjoinTuple
    rw [sup_assoc, ← adjoin_union]
    congr 2
    ext x
    constructor
    · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · exact ⟨Fin.castAdd _ i, Fin.append_left _ _ i⟩
      · exact ⟨Fin.natAdd _ i, Fin.append_right _ _ i⟩
    · rintro ⟨i, rfl⟩
      exact Fin.addCases (fun i => Or.inl ⟨i, (Fin.append_left _ _ i).symm⟩) (fun i => Or.inr ⟨i, (Fin.append_right _ _ i).symm⟩) i
  have g1 := isGaussTuple_append (isGaussTuple_append hGT ha) (isGaussTuple_mono ((app T a) ▸ hM) hb)
  let e : Fin (jT + 1 + N) → Fin (jT + N + 1) := Fin.append
    (Fin.append (fun i => Fin.castAdd 1 (Fin.castAdd N i)) fun i => Fin.natAdd (jT + N) i)
    fun i => Fin.castAdd 1 (Fin.natAdd jT i)
  have he : Function.Injective e := by
    intro x y h
    have hv := congrArg Fin.val h
    refine Fin.ext ?_
    revert hv
    refine Fin.addCases (fun x => Fin.addCases (fun x => ?_) (fun x => ?_) x) (fun x => ?_) x <;>
      refine Fin.addCases (fun y => Fin.addCases (fun y => ?_) (fun y => ?_) y) (fun y => ?_) y <;>
      simp only [e, Fin.append_left, Fin.append_right, Fin.val_castAdd, Fin.val_natAdd] <;> omega
  have g2 := isGaussTuple_comp_injective g1 e he
  have x1 : Fin.append (Fin.append T a) ![u] ∘ e = Fin.append (Fin.append T ![u]) a := funext fun x =>
    Fin.addCases (fun x => Fin.addCases (fun x => by simp [e]) (fun x => by simp [e]) x) (fun x => by simp [e]) x
  have x2 : Fin.append (Fin.append rT 1) ![r] ∘ e = Fin.append (Fin.append rT ![r]) 1 := funext fun x =>
    Fin.addCases (fun x => Fin.addCases (fun x => by simp [e]) (fun x => by simp [e]) x) (fun x => by simp [e]) x
  rw [x1, x2] at g2
  obtain ⟨S, h1, h2⟩ := existsTranslationFamily p hk c hB g K₀ hK C hC j r hR _ (Fin.append T ![u]) (Fin.append rT ![r]) (Fin.natAdd jT 0)
    (by simp) (fun i => Fin.addCases (fun i => by simp [hrT]) (fun i => by simpa using hR.1) i) N a j₀ g2 _ (app T ![u])
  exact ⟨u, r, hR.1, hR.2.1, hb, S, by simpa using h1 (Fin.natAdd jT 0), fun i => by simpa using h1 (Fin.castAdd 1 i),
    by simpa using h2⟩

end Desingularization.LogResolution.ThickLocalUniformization.TranslationFamilies
