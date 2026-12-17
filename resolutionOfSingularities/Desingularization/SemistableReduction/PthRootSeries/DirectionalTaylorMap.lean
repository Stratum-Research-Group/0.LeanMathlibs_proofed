import Desingularization.SemistableReduction.PthRootSeries.HasseDerivAlong
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.UniversalPolydiscs Finset.HasAntidiagonal

universe u
namespace Desingularization.SemistableReduction.ArtinSchreierDiscs.HasseDerivativeAlong

lemma sum_antidiagonal_nested_reindex {R : Type*} [AddCommMonoid R] (n : ℕ) (X : ℕ → ℕ → ℕ → ℕ → R) :
    ∑ ab ∈ antidiagonal n, ∑ aa ∈ antidiagonal ab.1, ∑ bb ∈ antidiagonal ab.2,
      X aa.1 bb.1 aa.2 bb.2 =
    ∑ nn ∈ antidiagonal n, ∑ x ∈ antidiagonal nn.1, ∑ y ∈ antidiagonal nn.2, X x.1 x.2 y.1 y.2 := by
  conv_lhs => rw [Finset.sum_congr rfl (fun ab _ => (Finset.sum_product' (antidiagonal ab.1)
    (antidiagonal ab.2) (fun aa bb => X aa.1 bb.1 aa.2 bb.2)).symm)]
  conv_rhs => rw [Finset.sum_congr rfl (fun nn _ => (Finset.sum_product' (antidiagonal nn.1)
    (antidiagonal nn.2) (fun x y => X x.1 x.2 y.1 y.2)).symm)]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  let F : (_ : ℕ × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ)) → (_ : ℕ × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ)) := fun x =>
    ⟨(x.2.1.1 + x.2.2.1, x.2.1.2 + x.2.2.2), ((x.2.1.1, x.2.2.1), (x.2.1.2, x.2.2.2))⟩
  apply Finset.sum_nbij' F F
  all_goals (try rintro ⟨⟨a, b⟩, ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩⟩ h)
  all_goals (try simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_product, mem_antidiagonal] at h)
  all_goals (try simp only [F, Finset.mem_coe, Finset.mem_sigma, Finset.mem_product, mem_antidiagonal,
    Sigma.mk.injEq, Prod.mk.injEq, heq_eq_eq])
  all_goals (try (obtain ⟨h1, h2, h3⟩ := h; simp only [and_true]; first | omega | (constructor <;> omega)))

section
variable {j : ℕ} {P : Type u} [NormedField P] {T : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P →ₐ[P] MvPowerSeries (Fin j) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)}

variable (T) in
noncomputable def lineTaylorCoeff (i : Fin j) (s : P) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (n : ℕ) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P :=
  ∑ x ∈ antidiagonal n, (s ^ x.1 * (1 - s) ^ x.2) • hasseDerivAlong T i x.1 (hasseDerivAlong T i x.2 f)

lemma hasseDerivAlong_hasseDerivAlong_mul (i : Fin j) (a b : ℕ) (f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :
    hasseDerivAlong T i a (hasseDerivAlong T i b (f * g)) = ∑ aa ∈ antidiagonal a, ∑ bb ∈ antidiagonal b,
      hasseDerivAlong T i aa.1 (hasseDerivAlong T i bb.1 f) * hasseDerivAlong T i aa.2 (hasseDerivAlong T i bb.2 g) := by
  rw [hasseDerivAlong_mul, hasseDerivAlong_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun bb _ => ?_)
  rw [hasseDerivAlong_mul]

lemma lineTaylorCoeff_mul (i : Fin j) (s : P) (f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (n : ℕ) :
    lineTaylorCoeff T i s (f * g) n = ∑ y ∈ antidiagonal n, lineTaylorCoeff T i s f y.1 * lineTaylorCoeff T i s g y.2 := by
  let X : ℕ → ℕ → ℕ → ℕ → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := fun a1 b1 a2 b2 =>
    ((s ^ a1 * (1 - s) ^ b1) • hasseDerivAlong T i a1 (hasseDerivAlong T i b1 f)) * ((s ^ a2 * (1 - s) ^ b2) • hasseDerivAlong T i a2 (hasseDerivAlong T i b2 g))
  have hL : lineTaylorCoeff T i s (f * g) n = ∑ ab ∈ antidiagonal n, ∑ aa ∈ antidiagonal ab.1,
      ∑ bb ∈ antidiagonal ab.2, X aa.1 bb.1 aa.2 bb.2 := by
    unfold lineTaylorCoeff
    refine Finset.sum_congr rfl (fun ab _ => ?_)
    rw [hasseDerivAlong_hasseDerivAlong_mul, Finset.smul_sum]
    refine Finset.sum_congr rfl (fun aa haa => ?_)
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl (fun bb hbb => ?_)
    rw [mem_antidiagonal] at haa hbb
    simp only [X, smul_mul_smul_comm]
    congr 1
    rw [← haa, ← hbb]; ring
  rw [hL, sum_antidiagonal_nested_reindex]
  unfold lineTaylorCoeff
  refine Finset.sum_congr rfl (fun nn _ => ?_)
  rw [Finset.sum_mul_sum]

lemma lineTaylorCoeff_add (i : Fin j) (s : P) (f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (n : ℕ) :
    lineTaylorCoeff T i s (f + g) n = lineTaylorCoeff T i s f n + lineTaylorCoeff T i s g n := by
  simp only [lineTaylorCoeff, hasseDerivAlong_add, smul_add, Finset.sum_add_distrib]

lemma lineTaylorCoeff_algebraMap (i : Fin j) (s c : P) (n : ℕ) :
    lineTaylorCoeff T i s (algebraMap P (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) c) n = if n = 0 then algebraMap P (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) c else 0 := by
  unfold lineTaylorCoeff
  by_cases hn : n = 0
  · subst hn; simp [hasseDerivAlong_algebraMap]
  · rw [if_neg hn]
    refine Finset.sum_eq_zero (fun x hx => ?_)
    rw [mem_antidiagonal] at hx
    rw [hasseDerivAlong_algebraMap]
    split_ifs with h1
    · rw [hasseDerivAlong_algebraMap, if_neg (by omega), smul_zero]
    · rw [hasseDerivAlong_map_zero, smul_zero]

lemma lineTaylorCoeff_zero (hT : ∀ f, constantCoeff (T f) = f) (i : Fin j) (s : P) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :
    lineTaylorCoeff T i s f 0 = f := by
  simp [lineTaylorCoeff, hasseDerivAlong_zero hT]

lemma erase_add_single_apply (i : Fin j) (K : Fin j →₀ ℕ) : K.erase i + Finsupp.single i (K i) = K := by
  ext m
  by_cases h : m = i
  · subst h; simp [Finsupp.erase_same]
  · simp [Finsupp.erase_ne h, Finsupp.single_apply, Ne.symm h]

lemma add_single_apply_self (i : Fin j) (z : Fin j →₀ ℕ) (a : ℕ) : (z + Finsupp.single i a) i = z i + a := by
  simp

lemma erase_add_single_of_apply_eq_zero (i : Fin j) (z : Fin j →₀ ℕ) (a : ℕ) (hz : z i = 0) :
    (z + Finsupp.single i a).erase i = z := by
  ext m
  by_cases h : m = i
  · subst h; simp [Finsupp.erase_same, hz]
  · simp [Finsupp.erase_ne h, Finsupp.single_apply, Ne.symm h]

variable (T) in
noncomputable def directionalTaylorMap (i : Fin j) (s : P) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : MvPowerSeries (Fin j) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :=
  fun K => hasseDeriv T (K.erase i) (lineTaylorCoeff T i s f (K i))

lemma coeff_directionalTaylorMap (i : Fin j) (s : P) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (K : Fin j →₀ ℕ) :
    coeff K (directionalTaylorMap T i s f) = hasseDeriv T (K.erase i) (lineTaylorCoeff T i s f (K i)) := rfl

lemma directionalTaylorMap_mul (i : Fin j) (s : P) (f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : directionalTaylorMap T i s (f * g) = directionalTaylorMap T i s f * directionalTaylorMap T i s g := by
  refine MvPowerSeries.ext (fun K => ?_)
  rw [coeff_directionalTaylorMap, lineTaylorCoeff_mul, hasseDeriv_sum, coeff_mul]
  simp only [hasseDeriv_mul]
  rw [← Finset.sum_product']
  apply Finset.sum_nbij'
      (fun x : (ℕ × ℕ) × ((Fin j →₀ ℕ) × (Fin j →₀ ℕ)) =>
        (x.2.1 + Finsupp.single i x.1.1, x.2.2 + Finsupp.single i x.1.2))
      (fun w : (Fin j →₀ ℕ) × (Fin j →₀ ℕ) => ((w.1 i, w.2 i), (w.1.erase i, w.2.erase i)))
  · rintro ⟨⟨a, b⟩, ⟨z1, z2⟩⟩ h
    simp only [Finset.mem_coe, Finset.mem_product, mem_antidiagonal] at h ⊢
    obtain ⟨h1, h2⟩ := h
    rw [show z1 + Finsupp.single i a + (z2 + Finsupp.single i b) = (z1 + z2) + Finsupp.single i (a + b) by
      rw [Finsupp.single_add]; abel, h2, h1, erase_add_single_apply]
  · rintro ⟨w1, w2⟩ h
    simp only [Finset.mem_coe, Finset.mem_product, mem_antidiagonal] at h ⊢
    subst h
    refine ⟨by simp, ?_⟩
    ext m; by_cases hm : m = i
    · subst hm; simp [Finsupp.erase_same]
    · simp [Finsupp.erase_ne hm]
  · rintro ⟨⟨a, b⟩, ⟨z1, z2⟩⟩ h
    simp only [Finset.mem_coe, Finset.mem_product, mem_antidiagonal] at h
    obtain ⟨h1, h2⟩ := h
    have hz : z1 i + z2 i = 0 := by
      have := congrArg (fun F : Fin j →₀ ℕ => F i) h2; simpa [Finsupp.erase_same] using this
    simp only [add_single_apply_self, erase_add_single_of_apply_eq_zero i z1 a (by omega),
      erase_add_single_of_apply_eq_zero i z2 b (by omega)]
    refine Prod.ext (Prod.ext ?_ ?_) rfl
    · show z1 i + a = a; omega
    · show z2 i + b = b; omega
  · rintro ⟨w1, w2⟩ _
    simp only [Prod.mk.injEq]
    exact ⟨erase_add_single_apply i w1, erase_add_single_apply i w2⟩
  · rintro ⟨⟨a, b⟩, ⟨z1, z2⟩⟩ h
    simp only [Finset.mem_product, mem_antidiagonal] at h
    obtain ⟨h1, h2⟩ := h
    have hz : z1 i + z2 i = 0 := by
      have := congrArg (fun F : Fin j →₀ ℕ => F i) h2; simpa [Finsupp.erase_same] using this
    simp only [coeff_directionalTaylorMap, add_single_apply_self, erase_add_single_of_apply_eq_zero i z1 a (by omega),
      erase_add_single_of_apply_eq_zero i z2 b (by omega)]
    rw [show z1 i = 0 by omega, show z2 i = 0 by omega, zero_add, zero_add]
end

end Desingularization.SemistableReduction.ArtinSchreierDiscs.HasseDerivativeAlong
