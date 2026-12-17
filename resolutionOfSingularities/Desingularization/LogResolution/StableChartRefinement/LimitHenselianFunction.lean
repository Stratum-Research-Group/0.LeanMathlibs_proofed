import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.StableChartRefinement.ApproximateSolutions
open MvPolynomial Filter Topology
universe u
namespace Desingularization.LogResolution.PushedBall
namespace TateAlgebraHensel

variable {A : Type u} [CommRing A] {e : ℕ} {F : Type u} [NormedField F] [IsUltrametricDist F] [CompleteSpace F]

theorem isHenselianFunctionWithResidue_limUnder_coeff (I I₀ : Ideal A)
    (hθ : ∀ (π : A →+* F) (hπ : Desingularization.HenselianFunctions.IsAdmissible I π), ∃ θ : ℝ, ∃ h0 : 0 ≤ θ, θ < 1 ∧ I₀ ≤ closedBallIdeal π hπ.1 θ h0)
    {m : ℕ} (G' : Fin m → MvPolynomial (Fin m) (MvPolynomial (Fin e) A)) (y₀ : Fin m → MvPolynomial (Fin e) A)
    (z : MvPolynomial (Fin m) (MvPolynomial (Fin e) A)) (b₀ : MvPolynomial (Fin e) A)
    (hG' : ∀ i, aeval y₀ (G' i) ∈ I.map (C : A →+* MvPolynomial (Fin e) A))
    (hjac : ∀ i l, aeval y₀ (pderiv l (G' i)) - (if i = l then 1 else 0) ∈ I.map (C : A →+* MvPolynomial (Fin e) A))
    (hz : aeval y₀ z - b₀ ∈ I.map (C : A →+* MvPolynomial (Fin e) A))
    (Y : ℕ → Fin m → MvPolynomial (Fin e) A)
    (hY : ∀ n, (∀ i, aeval (Y n) (G' i) ∈ (I₀.map (C : A →+* MvPolynomial (Fin e) A)) ^ (n + 1)) ∧
      (∀ i, Y n i - y₀ i ∈ I₀.map (C : A →+* MvPolynomial (Fin e) A)) ∧
      ∀ i, Y (n + 1) i - Y n i ∈ (I₀.map (C : A →+* MvPolynomial (Fin e) A)) ^ (n + 1))
    (d : Fin e →₀ ℕ) :
    Desingularization.HenselianFunctions.IsHenselianFunctionWithResidue I (fun π : A →+* F => limUnder atTop fun n => π (coeff d (aeval (Y n) z))) (b₀.coeff d) := by
  classical
  set N : Finset (Fin e →₀ ℕ) := Finset.Iic d with hNdef
  have hN : ∀ a ∈ N, ∀ b ≤ a, b ∈ N := fun a ha b hb => Finset.mem_Iic.2 (hb.trans (Finset.mem_Iic.1 ha))
  have hdN : d ∈ N := Finset.mem_Iic.2 le_rfl
  let Gw : Fin m × N → MvPolynomial (Fin m × N) A := fun k => coeff (k.2 : Fin e →₀ ℕ) (evalTruncatedGenericPoint N (G' k.1))
  let y₀w : Fin m × N → A := fun k => coeff (k.2 : Fin e →₀ ℕ) (y₀ k.1)
  let zw : MvPolynomial (Fin m × N) A := coeff d (evalTruncatedGenericPoint N z)
  have hGw : ∀ k, aeval y₀w (Gw k) ∈ I := fun k => by
    simp only [Gw, y₀w]
    rw [aeval_coeff_evalTruncatedGenericPoint N hN y₀ (G' k.1) k.2 k.2.2]
    exact mem_map_C_iff.1 (hG' k.1) _
  have hJw : ∃ u : A, u * (Matrix.of fun i j => aeval y₀w (pderiv j (Gw i))).det - 1 ∈ I :=
    ⟨1, by rw [one_mul]; exact det_jacobian_evalTruncatedGenericPoint_sub_one_mem I N hN G' y₀ hjac⟩
  obtain ⟨q, eq, hq0, hqsol⟩ := Desingularization.HenselianFunctions.IsHenselianFunction.exists_of_fintype_of_jacobian_unit (F := F) (I := I) Gw y₀w hGw hJw
  refine ⟨q, rename eq zw, ?_, ?_⟩
  · rw [aeval_rename]
    have : q.y₀ ∘ eq = y₀w := funext hq0
    rw [this]
    simp only [zw, y₀w]
    rw [aeval_coeff_evalTruncatedGenericPoint N hN y₀ z d hdN, ← AddMonoidAlgebra.coeff_sub_apply]
    exact mem_map_C_iff.1 hz d
  · intro π hπ y hy
    show (limUnder atTop fun n => π (coeff d (aeval (Y n) z))) = _
    obtain ⟨θ, h0, hθ1, hb⟩ := hθ π hπ
    have hYl := fun k : Fin m × N =>
      tendsto_coeff_limUnder_of_sub_mem_pow π hπ.1 I₀ θ h0 hθ1 hb (fun n => Y n k.1) (fun n => (hY n).2.2 k.1) (k.2 : Fin e →₀ ℕ)
    set X : Fin m × N → F := fun k => limUnder atTop fun n => π (coeff (k.2 : Fin e →₀ ℕ) (Y n k.1)) with hX
    have ev : ∀ (W : MvPolynomial (Fin m × N) A) n,
        eval₂ π (fun k' : Fin m × N => π (coeff (k'.2 : Fin e →₀ ℕ) (Y n k'.1))) W =
          π (aeval (fun k' : Fin m × N => coeff (k'.2 : Fin e →₀ ℕ) (Y n k'.1)) W) :=
      fun W n => Desingularization.HenselianFunctions.IsHenselianFunction.eval₂_map_eq_aeval π (fun k' : Fin m × N => coeff (k'.2 : Fin e →₀ ℕ) (Y n k'.1)) W
    have hT : ∀ W : MvPolynomial (Fin m × N) A, Tendsto
        (fun n => π (aeval (fun k' : Fin m × N => coeff (k'.2 : Fin e →₀ ℕ) (Y n k'.1)) W)) atTop
        (𝓝 (eval₂ π X W)) := by
      intro W
      have := tendsto_eval₂ π W (fun n k' => π (coeff (k'.2 : Fin e →₀ ℕ) (Y n k'.1))) X (fun k' => (hYl k').1)
      simpa only [ev] using this
    have hXsol : ∀ k, eval₂ π X (Gw k) = 0 := by
      intro k
      refine tendsto_nhds_unique (hT (Gw k)) (tendsto_zero_of_norm_le_pow _ θ h0 hθ1 (fun n => ?_))
      simp only [Gw]
      rw [aeval_coeff_evalTruncatedGenericPoint N hN (Y n) (G' k.1) k.2 k.2.2]
      exact norm_coeff_le_pow_of_mem_map_pow π hπ.1 I₀ θ h0 hb (n + 1) _ ((hY n).1 k.1) _
    have hXnear : ∀ k, ‖X k - π (y₀w k)‖ < 1 := by
      intro k
      have h1 := (hYl k).2 0
      have h2 := norm_coeff_le_pow_of_mem_map_pow π hπ.1 I₀ θ h0 hb 1 _ (by rw [pow_one]; exact (hY 0).2.1 k.1) (k.2 : Fin e →₀ ℕ)
      have hsplit : X k - π (y₀w k) = (X k - π (coeff (k.2 : Fin e →₀ ℕ) (Y 0 k.1))) +
          π (coeff (k.2 : Fin e →₀ ℕ) (Y 0 k.1 - y₀ k.1)) := by
        rw [AddMonoidAlgebra.coeff_sub_apply, map_sub]; simp only [y₀w]; ring
      rw [hsplit]
      refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ ?_)
      · exact lt_of_le_of_lt h1 (by rw [zero_add, pow_one]; exact hθ1)
      · exact lt_of_le_of_lt h2 (by rw [pow_one]; exact hθ1)
    have hX' : q.IsHenselSolution π (X ∘ eq.symm) := (hqsol π _).2
      ⟨fun k => by simpa [Function.comp_def] using hXsol k, fun k => by simpa using hXnear k⟩
    obtain ⟨y', -, huniq⟩ := Desingularization.HenselianFunctions.IsHenselianFunction.existsUnique_isHenselSolution q π hπ
    have hyX : y = X ∘ eq.symm := (huniq y hy).trans (huniq _ hX').symm
    rw [hyX, eval₂_rename]
    have hc : (X ∘ eq.symm) ∘ eq = X := by funext k; simp
    rw [hc]
    have := hT zw
    simp only [zw] at this
    simp only [aeval_coeff_evalTruncatedGenericPoint N hN _ z d hdN] at this
    exact this.limUnder_eq

end TateAlgebraHensel
end Desingularization.LogResolution.PushedBall
