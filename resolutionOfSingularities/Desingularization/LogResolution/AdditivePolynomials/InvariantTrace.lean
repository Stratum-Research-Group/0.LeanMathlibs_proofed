import Desingularization.LogResolution.AdditivePolynomials.FrameReduction
universe u
namespace Desingularization.LogResolution.AnalyticFrames.ReducedInvariants

section
variable {G B : Type u} [Group G] [Fintype G] [CommRing B] [MulSemiringAction G B]

def IsFiniteSumMulSmul (F : G → B) : Prop := ∃ (ι : Type) (_ : Fintype ι) (x y : ι → B), ∀ g, F g = ∑ i, x i * g • y i

lemma isFiniteSumMulSmul_one : IsFiniteSumMulSmul (fun _ : G => (1 : B)) :=
  ⟨Unit, inferInstance, fun _ => 1, fun _ => 1, fun g => by simp⟩

lemma isFiniteSumMulSmul_mul {F F' : G → B} (h : IsFiniteSumMulSmul F) (h' : IsFiniteSumMulSmul F') : IsFiniteSumMulSmul (fun g => F g * F' g) := by
  obtain ⟨ι, _, x, y, hF⟩ := h
  obtain ⟨ι', _, x', y', hF'⟩ := h'
  refine ⟨ι × ι', inferInstance, fun k => x k.1 * x' k.2, fun k => y k.1 * y' k.2, fun g => ?_⟩
  show F g * F' g = _
  rw [hF, hF', Finset.sum_mul_sum, ← Finset.univ_product_univ, Finset.sum_product]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => ?_
  rw [smul_mul']; ring

lemma isFiniteSumMulSmul_prod (s : Finset G) (F : G → G → B) (h : ∀ d ∈ s, IsFiniteSumMulSmul (F d)) :
    IsFiniteSumMulSmul (fun g => ∏ d ∈ s, F d g) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (isFiniteSumMulSmul_one : IsFiniteSumMulSmul (fun _ : G => (1 : B)))
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact isFiniteSumMulSmul_mul (h a (Finset.mem_insert_self _ _)) (ih fun d hd => h d (Finset.mem_insert_of_mem hd))

def invariantsSubring : Subring B where
  carrier := {b | ∀ g : G, g • b = b}
  mul_mem' {a b} ha hb g := by rw [smul_mul', ha g, hb g]
  one_mem' g := smul_one g
  add_mem' {a b} ha hb g := by rw [smul_add, ha g, hb g]
  zero_mem' g := smul_zero g
  neg_mem' {a} ha g := by rw [smul_neg, ha g]

def trace (b : B) : B := ∑ g : G, g • b

lemma trace_mem_invariantsSubring (b : B) : trace (G := G) b ∈ invariantsSubring (G := G) := by
  intro h
  simp only [trace, Finset.smul_sum, smul_smul]
  exact Fintype.sum_bijective (h * ·) (Group.mulLeft_bijective h) _ _ fun _ => rfl

instance instIsInvariantInvariantsSubring : Algebra.IsInvariant (invariantsSubring (G := G) (B := B)) B G :=
  ⟨fun b hb => ⟨⟨b, hb⟩, rfl⟩⟩

theorem exists_sum_smul_eq_one
    (hfree : ∀ d : G, d ≠ 1 → (1 : B) ∈ Ideal.span (Set.range fun b : B => d • b - b)) :
    ∃ w : B, ∑ g : G, g • w = 1 := by
  classical
  have hfac : ∀ d : G, ∃ F : G → B, IsFiniteSumMulSmul F ∧ F 1 = 1 ∧ (d ≠ 1 → F d = 0) := by
    intro d
    by_cases hd : d = 1
    · exact ⟨fun _ => 1, isFiniteSumMulSmul_one, rfl, fun h => absurd hd h⟩
    obtain ⟨n, f, gg, hsum⟩ := Submodule.mem_span_set'.1 (hfree d hd)
    choose b hb using fun i => (gg i).2
    have hs : ∑ i, f i * (d • b i - b i) = 1 := by
      rw [← hsum]; refine Finset.sum_congr rfl fun i _ => ?_; rw [← hb i, smul_eq_mul]
    refine ⟨fun g => 1 - ∑ i, f i * (g • b i - b i), ?_, by simp, fun _ => by show 1 - _ = 0; rw [hs, sub_self]⟩
    refine ⟨Option (Fin n), inferInstance, fun o => o.elim (1 + ∑ i, f i * b i) (fun i => -f i),
      fun o => o.elim 1 b, fun g => ?_⟩
    rw [Fintype.sum_option]
    simp only [Option.elim, smul_one, mul_one, mul_sub, Finset.sum_sub_distrib, neg_mul,
      Finset.sum_neg_distrib]
    ring
  choose F hFrep hF1 hF0 using hfac
  obtain ⟨ι, _, x, y, hH⟩ := isFiniteSumMulSmul_prod Finset.univ F (fun d _ => hFrep d)
  have hH1 : ∀ g : G, (∏ d, F d g) = if g = 1 then 1 else 0 := by
    intro g
    split_ifs with hg
    · subst hg; exact Finset.prod_eq_one fun d _ => hF1 d
    · exact Finset.prod_eq_zero (Finset.mem_univ g) (hF0 g hg)
  have key : ∑ i, trace (G := G) (x i) * y i = 1 := by
    have e : ∀ σ : G, ∑ i, σ • x i * y i = σ • (if σ⁻¹ = (1 : G) then (1 : B) else 0) := by
      intro σ
      rw [← hH1, show (∏ d, F d σ⁻¹) = ∑ i, x i * σ⁻¹ • y i from hH σ⁻¹, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_mul', smul_inv_smul]
    simp only [trace, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [e, inv_eq_one]
    rw [Finset.sum_eq_single (1 : G)]
    · simp
    · intro σ _ hσ; simp [hσ]
    · simp
  let A := invariantsSubring (G := G) (B := B)
  let T : Ideal ↥A := Ideal.span (Set.range fun b : B => (Subtype.mk (trace (G := G) b) (trace_mem_invariantsSubring b) : invariantsSubring (G := G) (B := B)))
  have hint : Algebra.IsIntegral A B := Algebra.IsInvariant.isIntegral A B G
  have hmap : T.map (algebraMap A B) = ⊤ := by
    rw [Ideal.eq_top_iff_one, ← key]
    refine Ideal.sum_mem _ fun i _ => Ideal.mul_mem_right _ _ ?_
    exact Ideal.mem_map_of_mem (algebraMap A B) (Ideal.subset_span (Set.mem_range_self
      (f := fun b : B => (Subtype.mk (trace (G := G) b) (trace_mem_invariantsSubring b) : invariantsSubring (G := G) (B := B))) (x i)))
  have hker : RingHom.ker (algebraMap A B) ≤ T := by
    intro a ha
    have : (a : B) = 0 := ha
    rw [show a = 0 from Subtype.ext this]; exact T.zero_mem
  have hT := (Ideal.map_eq_top_iff_of_ker_le (algebraMap A B) hker
    (fun b => Algebra.IsIntegral.isIntegral b)).1 hmap
  have h1 : (1 : ↥A) ∈ T := hT ▸ Submodule.mem_top
  obtain ⟨n, f, gg, hsum⟩ := Submodule.mem_span_set'.1 h1
  choose w hw using fun i => (gg i).2
  refine ⟨∑ i, (f i : B) * w i, ?_⟩
  have e1 := congrArg A.subtype hsum
  simp only [map_sum, map_one, Subring.coe_subtype, smul_eq_mul, Subring.coe_mul] at e1
  have hfix : ∀ i (g : G), g • (f i : B) = f i := fun i g => (f i).2 g
  calc ∑ g : G, g • ∑ i, (f i : B) * w i = ∑ i, (f i : B) * trace (G := G) (w i) := by
        simp only [Finset.smul_sum, smul_mul', hfix, trace, Finset.mul_sum]
        exact Finset.sum_comm
    _ = ∑ i, (f i : B) * (gg i : B) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← hw i]
    _ = 1 := e1

end

end Desingularization.LogResolution.AnalyticFrames.ReducedInvariants
