import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.LogChartDefs
open scoped BigOperators
namespace Desingularization.SemistableReduction.LevelIdeals
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts
universe u

section
variable {G H : Type*} [CommGroup G] [CommGroup H] {r r' : ℕ}

def laurentMonomial (u : Fin r → G) (a : Fin r → ℤ) : G := ∏ i, u i ^ a i

theorem laurentMonomial_add_exponents (u : Fin r → G) (a b : Fin r → ℤ) : laurentMonomial u (a + b) = laurentMonomial u a * laurentMonomial u b := by
  simp [laurentMonomial, zpow_add, Finset.prod_mul_distrib]

theorem laurentMonomial_zero (u : Fin r → G) : laurentMonomial u 0 = 1 := by simp [laurentMonomial]

def laurentMonomialHom (u : Fin r → G) : (Fin r → ℤ) →+ Additive G where
  toFun a := Additive.ofMul (laurentMonomial u a)
  map_zero' := by rw [laurentMonomial_zero]; rfl
  map_add' a b := by rw [laurentMonomial_add_exponents]; rfl

theorem laurentMonomial_neg (u : Fin r → G) (a : Fin r → ℤ) : laurentMonomial u (-a) = (laurentMonomial u a)⁻¹ := by
  simp [laurentMonomial]

theorem laurentMonomial_sub (u : Fin r → G) (a b : Fin r → ℤ) : laurentMonomial u (a - b) = laurentMonomial u a * (laurentMonomial u b)⁻¹ := by
  rw [sub_eq_add_neg, laurentMonomial_add_exponents, laurentMonomial_neg]

theorem laurentMonomial_nsmul (u : Fin r → G) (n : ℕ) (a : Fin r → ℤ) : laurentMonomial u (n • a) = laurentMonomial u a ^ n :=
  (laurentMonomialHom u).map_nsmul n a

theorem laurentMonomial_zsmul (u : Fin r → G) (n : ℤ) (a : Fin r → ℤ) : laurentMonomial u (n • a) = laurentMonomial u a ^ n :=
  (laurentMonomialHom u).map_zsmul n a

theorem laurentMonomial_sum (u : Fin r → G) {ι : Type*} (s : Finset ι) (b : ι → Fin r → ℤ) : laurentMonomial u (∑ j ∈ s, b j) = ∏ j ∈ s, laurentMonomial u (b j) :=
  map_sum (laurentMonomialHom u) b s

theorem laurentMonomial_mul_pointwise (u v : Fin r → G) (a : Fin r → ℤ) : laurentMonomial (fun i => u i * v i) a = laurentMonomial u a * laurentMonomial v a := by
  simp [laurentMonomial, mul_zpow, Finset.prod_mul_distrib]

theorem map_laurentMonomial (φ : G →* H) (u : Fin r → G) (a : Fin r → ℤ) : φ (laurentMonomial u a) = laurentMonomial (fun i => φ (u i)) a := by
  simp [laurentMonomial, map_prod, map_zpow]

theorem addMonoidHom_apply_eq_sum_single (F : (Fin r → ℤ) →+ (Fin r' → ℤ)) (b : Fin r → ℤ) : F b = ∑ j, b j • F (Pi.single j 1) := by
  classical
  conv_lhs => rw [← Finset.univ_sum_single b]
  rw [map_sum]; refine Finset.sum_congr rfl fun j _ => ?_
  have : Pi.single j (b j) = b j • (Pi.single j 1 : Fin r → ℤ) := by
    ext l; by_cases h : l = j <;> simp [h]
  rw [this, map_zsmul]

theorem laurentMonomial_comp (u : Fin r' → G) (F : (Fin r → ℤ) →+ (Fin r' → ℤ)) (a : Fin r → ℤ) :
    laurentMonomial u (F a) = laurentMonomial (fun i => laurentMonomial u (F (Pi.single i 1))) a := by
  rw [addMonoidHom_apply_eq_sum_single F a, laurentMonomial_sum]
  exact Finset.prod_congr rfl fun j _ => laurentMonomial_zsmul u _ _
end

section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Field K] [Algebra k K] {r : ℕ}

def changeCoordPair (c : Fin r → kˣ) (F : (Fin r → ℤ) ≃+ (Fin r → ℤ)) (q : k × (Fin r → ℤ)) : k × (Fin r → ℤ) :=
  (q.1 * (laurentMonomial c q.2 : kˣ), F q.2)

def changeCoordPairInv (c : Fin r → kˣ) (F : (Fin r → ℤ) ≃+ (Fin r → ℤ)) (q : k × (Fin r → ℤ)) : k × (Fin r → ℤ) :=
  (q.1 * ((laurentMonomial c (F.symm q.2))⁻¹ : kˣ), F.symm q.2)

def changeCoordVertices {m : ℕ} (c : Fin r → kˣ) (F : (Fin r → ℤ) ≃+ (Fin r → ℤ)) (t : Fin m → Fin r → kˣ) : Fin m → Fin r → kˣ :=
  fun s i => c i * laurentMonomial (t s) (F (Pi.single i 1))

theorem changeCoordPair_changeCoordPairInv (c : Fin r → kˣ) (F : (Fin r → ℤ) ≃+ (Fin r → ℤ)) (q : k × (Fin r → ℤ)) : changeCoordPair c F (changeCoordPairInv c F q) = q := by
  obtain ⟨d, a⟩ := q
  simp [changeCoordPair, changeCoordPairInv]

theorem preimage_changeCoordPair_polytopeMonoid {m : ℕ} (c : Fin r → kˣ) (F : (Fin r → ℤ) ≃+ (Fin r → ℤ)) (t : Fin m → Fin r → kˣ) :
    changeCoordPair c F ⁻¹' polytopeMonoid vk t = polytopeMonoid vk (changeCoordVertices c F t) := by
  ext q
  refine forall_congr' fun s => ?_
  have h : laurentMonomial (changeCoordVertices c F t s) q.2 = laurentMonomial c q.2 * laurentMonomial (t s) (F q.2) := by
    rw [show F q.2 = F.toAddMonoidHom q.2 from rfl, laurentMonomial_comp, ← laurentMonomial_mul_pointwise]; rfl
  show vk (q.1 * (laurentMonomial c q.2 : kˣ) * (laurentMonomial (t s) (F q.2) : kˣ)) ≤ 1 ↔ vk (q.1 * (laurentMonomial (changeCoordVertices c F t s) q.2 : kˣ)) ≤ 1
  rw [h, Units.val_mul, mul_assoc]

theorem monomialTerm_eq_monomialTerm_changeCoordPair (c : Fin r → kˣ) (F : (Fin r → ℤ) ≃+ (Fin r → ℤ)) (e x : Fin r → Kˣ)
    (hx : ∀ i, (x i : K) = monomialTerm e ((c i : k), F (Pi.single i 1))) (q : k × (Fin r → ℤ)) : monomialTerm x q = monomialTerm e (changeCoordPair c F q) := by
  have h1 : x = fun i => Units.map (algebraMap k K : k →* K) (c i) * laurentMonomial e (F (Pi.single i 1)) := by
    funext i; exact Units.ext (hx i)
  have h2 : laurentMonomial x q.2 = Units.map (algebraMap k K : k →* K) (laurentMonomial c q.2) * laurentMonomial e (F q.2) := by
    rw [h1, laurentMonomial_mul_pointwise, map_laurentMonomial, show F q.2 = F.toAddMonoidHom q.2 from rfl, laurentMonomial_comp]; rfl
  show algebraMap k K q.1 * (laurentMonomial x q.2 : Kˣ) = algebraMap k K (q.1 * (laurentMonomial c q.2 : kˣ)) * (laurentMonomial e (F q.2) : Kˣ)
  rw [h2, Units.val_mul, map_mul, mul_assoc]; rfl

theorem changeCoordPair_pow_div_nsmul_sub (c : Fin r → kˣ) (F : (Fin r → ℤ) ≃+ (Fin r → ℤ)) (p q : k × (Fin r → ℤ)) (n : ℕ) :
    changeCoordPair c F (p.1 ^ n / q.1, n • p.2 - q.2) = ((changeCoordPair c F p).1 ^ n / (changeCoordPair c F q).1, n • (changeCoordPair c F p).2 - (changeCoordPair c F q).2) := by
  refine Prod.ext ?_ ?_
  · show p.1 ^ n / q.1 * (laurentMonomial c (n • p.2 - q.2) : kˣ) = (p.1 * (laurentMonomial c p.2 : kˣ)) ^ n / (q.1 * (laurentMonomial c q.2 : kˣ))
    rw [laurentMonomial_sub, laurentMonomial_nsmul, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val, mul_pow, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
    ring
  · show F (n • p.2 - q.2) = n • F p.2 - F q.2
    rw [map_sub, map_nsmul]

theorem isLogChart_changeCoord [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] (π : IdealSheaf vk K) (A : Subalgebra vk.integer K) {c₁ d₁ : ℕ} (e : Fin r → Kˣ) (Q : Set (k × (Fin r → ℤ)))
    (y : Fin c₁ → K) (W : Fin d₁ → K) (a₀ : k × (Fin r → ℤ)) (h : IsLogChart π A e Q y W a₀)
    (c : Fin r → kˣ) (F : (Fin r → ℤ) ≃+ (Fin r → ℤ)) (x : Fin r → Kˣ)
    (hx : ∀ i, (x i : K) = monomialTerm e ((c i : k), F (Pi.single i 1))) :
    IsLogChart π A x (changeCoordPair c F ⁻¹' Q) y W (changeCoordPairInv c F a₀) := by
  obtain ⟨h1, ⟨m, t, hm, hQ⟩, h3, h4, h5, h6, h7, h8⟩ := h
  have hT := monomialTerm_eq_monomialTerm_changeCoordPair c F e x hx
  have hgen : {f : K | ∃ q ∈ changeCoordPair c F ⁻¹' Q, f = monomialTerm x q} = {f | ∃ q ∈ Q, f = monomialTerm e q} := by
    ext f; constructor
    · rintro ⟨q, hq, rfl⟩; exact ⟨_, hq, hT q⟩
    · rintro ⟨q, hq, rfl⟩
      exact ⟨changeCoordPairInv c F q, by show changeCoordPair c F (changeCoordPairInv c F q) ∈ Q; rw [changeCoordPair_changeCoordPairInv]; exact hq, by rw [hT, changeCoordPair_changeCoordPairInv]⟩
  have hP : monoidTermAlgebra (vk := vk) x (changeCoordPair c F ⁻¹' Q) y W = monoidTermAlgebra e Q y W := by
    unfold monoidTermAlgebra; rw [hgen]
  refine ⟨h1, ⟨m, changeCoordVertices c F t, hm, by rw [hQ, preimage_changeCoordPair_polytopeMonoid]⟩, by rw [hP]; exact h3, ?_, ?_, ?_, ?_, ?_⟩
  · have hinj : Function.Injective (fun t : (Fin r → ℤ) × ((Fin c₁ ⊕ Fin d₁) →₀ ℕ) => (F t.1, t.2)) := by
      rintro ⟨a, b⟩ ⟨a', b'⟩ hab
      simp only [Prod.mk.injEq] at hab
      exact Prod.ext (F.injective hab.1) hab.2
    have h9 := (LinearIndependent.comp h4 _ hinj).units_smul (fun t => laurentMonomial c t.1)
    have h10 : (fun t : (Fin r → ℤ) × ((Fin c₁ ⊕ Fin d₁) →₀ ℕ) => Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial x t.1 * t.2.prod fun i n => Sum.elim y W i ^ n) =
        (fun t : (Fin r → ℤ) × ((Fin c₁ ⊕ Fin d₁) →₀ ℕ) => laurentMonomial c t.1) • ((fun t : (Fin r → ℤ) × ((Fin c₁ ⊕ Fin d₁) →₀ ℕ) => Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial e t.1 * t.2.prod fun i n => Sum.elim y W i ^ n) ∘
          fun t : (Fin r → ℤ) × ((Fin c₁ ⊕ Fin d₁) →₀ ℕ) => (F t.1, t.2)) := by
      funext t
      have h11 : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial x t.1 = algebraMap k K ((laurentMonomial c t.1 : kˣ) : k) * Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial e (F t.1) := by
        have := hT (1, t.1)
        simp only [monomialTerm, changeCoordPair, map_one, one_mul] at this
        exact this
      show Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial x t.1 * _ = (laurentMonomial c t.1 : kˣ) • (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial e (F t.1) * _)
      rw [h11, Units.smul_def, Algebra.smul_def, mul_assoc]
    show LinearIndependent k _
    rw [h10]; exact h9
  · show changeCoordPair c F (changeCoordPairInv c F a₀) ∈ Q
    rw [changeCoordPair_changeCoordPairInv]; exact h5
  · exact mul_ne_zero h6 (Units.ne_zero _)
  · intro q hq hq0
    obtain ⟨n, hn⟩ := h7 (changeCoordPair c F q) hq (mul_ne_zero hq0 (Units.ne_zero _))
    refine ⟨n, ?_⟩
    show changeCoordPair c F _ ∈ Q
    rw [changeCoordPair_pow_div_nsmul_sub, changeCoordPair_changeCoordPairInv]; exact hn
  · intro R hR
    rw [h8 R hR, hT, changeCoordPair_changeCoordPairInv]
end
end Desingularization.SemistableReduction.LevelIdeals
