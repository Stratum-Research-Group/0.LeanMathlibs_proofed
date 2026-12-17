import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CompleteNakayama.TiltingSncComparison
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison

open IsLocalRing

universe u

namespace CompleteNakayama

theorem mem_span_of_forall_mem_span_sup_smul_top {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (I : Ideal R) [IsPrecomplete I R] [IsHausdorff I M] {r : ℕ} (g : Fin r → M)
    (h : ∀ x : M, x ∈ Submodule.span R (Set.range g) ⊔ I • (⊤ : Submodule R M)) :
    ∀ x : M, x ∈ Submodule.span R (Set.range g) := by
  have step : ∀ (n : ℕ) (y : M), ∃ c : Fin r → R, y ∈ I ^ n • (⊤ : Submodule R M) →
      (∀ i, c i ∈ I ^ n) ∧ y - ∑ i, c i • g i ∈ I ^ (n + 1) • (⊤ : Submodule R M) := by
    intro n y
    by_cases hy : y ∈ I ^ n • (⊤ : Submodule R M)
    · have hle : I ^ n • (⊤ : Submodule R M) ≤
          I ^ n • Submodule.span R (Set.range g) ⊔ I ^ (n + 1) • (⊤ : Submodule R M) := by
        calc I ^ n • (⊤ : Submodule R M)
            ≤ I ^ n • (Submodule.span R (Set.range g) ⊔ I • (⊤ : Submodule R M)) :=
              Submodule.smul_mono le_rfl (fun x _ => h x)
          _ = I ^ n • Submodule.span R (Set.range g) ⊔ I ^ (n + 1) • (⊤ : Submodule R M) := by
              rw [Submodule.smul_sup, pow_succ, Submodule.mul_smul]
      obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp (hle hy)
      obtain ⟨c, hc, hca⟩ := (Submodule.mem_ideal_smul_span_iff_exists_sum _ g a).mp ha
      refine ⟨fun i => c i, fun _ => ⟨hc, ?_⟩⟩
      rw [Finsupp.sum_fintype _ _ (fun i => zero_smul R (g i))] at hca
      rw [hca, ← hab, add_sub_cancel_left]
      exact hb
    · exact ⟨0, fun h' => absurd h' hy⟩
  intro x
  choose c hc using step
  let y : ℕ → M := fun n => Nat.rec (motive := fun _ => M) x (fun n yn => yn - ∑ i, c n yn i • g i) n
  have hys : ∀ n, y (n + 1) = y n - ∑ i, c n (y n) i • g i := fun n => rfl
  have hyI : ∀ n, y n ∈ I ^ n • (⊤ : Submodule R M) := by
    intro n
    induction n with
    | zero => rw [pow_zero, Ideal.one_eq_top, Submodule.top_smul]; exact Submodule.mem_top
    | succ n ih => rw [hys]; exact (hc n (y n) ih).2
  have hcI : ∀ n i, c n (y n) i ∈ I ^ n := fun n i => (hc n (y n) (hyI n)).1 i
  let S : ℕ → Fin r → R := fun n i => ∑ k ∈ Finset.range n, c k (y k) i
  have hyS : ∀ n, y n = x - ∑ i, S n i • g i := by
    intro n
    induction n with
    | zero => simp [S, y]
    | succ n ih =>
      calc y (n + 1) = y n - ∑ i, c n (y n) i • g i := hys n
        _ = (x - ∑ i, S n i • g i) - ∑ i, c n (y n) i • g i := by rw [← ih]
        _ = x - ∑ i, S (n + 1) i • g i := by
          simp only [S, Finset.sum_range_succ, add_smul, Finset.sum_add_distrib]
          abel
  have hmemR : ∀ (n : ℕ) (a : R), a ∈ (I ^ n • (⊤ : Submodule R R)) ↔ a ∈ I ^ n := by
    intro n a
    rw [smul_eq_mul, Ideal.mul_top]
  have hcauchy : ∀ i, ∀ {m n : ℕ}, m ≤ n → S m i ≡ S n i [SMOD (I ^ m • (⊤ : Submodule R R))] := by
    intro i m n hmn
    rw [SModEq.sub_mem, hmemR]
    have : S m i - S n i = -∑ k ∈ Finset.Ico m n, c k (y k) i := by
      simp only [S]
      rw [Finset.sum_Ico_eq_sub _ hmn]
      abel
    rw [this]
    refine neg_mem (Ideal.sum_mem _ fun k hk => ?_)
    exact Ideal.pow_le_pow_right (Finset.mem_Ico.mp hk).1 (hcI k i)
  choose a ha using fun i => IsPrecomplete.prec (I := I) inferInstance (hcauchy i)
  have key : x - ∑ i, a i • g i = 0 := by
    refine IsHausdorff.haus (I := I) inferInstance _ fun n => ?_
    rw [SModEq.sub_mem, sub_zero]
    have e : x - ∑ i, a i • g i = y n + ∑ i, (S n i - a i) • g i := by
      rw [hyS n]
      simp only [sub_smul, Finset.sum_sub_distrib]
      abel
    rw [e]
    refine Submodule.add_mem _ (hyI n) (Submodule.sum_mem _ fun i _ => ?_)
    have hi : S n i - a i ∈ I ^ n := by
      have := ha i n
      rw [SModEq.sub_mem, hmemR] at this
      exact this
    exact Submodule.smul_mem_smul hi Submodule.mem_top
  rw [sub_eq_zero] at key
  rw [key]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

end CompleteNakayama

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison.CompleteNakayama in
theorem completeNakayamaFiniteness : CompleteNakayamaFiniteness.{u} := by
  intro A A' _ _ _ _ _ _ _ _ hA _ hk hfin
  obtain ⟨k, hk⟩ := hk
  classical
  have : IsAdicComplete (maximalIdeal A) A := hA
  have hmap : (maximalIdeal A).map (algebraMap A A') ≤ maximalIdeal A' := by
    rw [Ideal.map_le_iff_le_comap]
    intro x hx
    rw [Ideal.mem_comap, mem_maximalIdeal, mem_nonunits_iff]
    exact fun hu => (mem_maximalIdeal x).mp hx (isUnit_of_map_unit (algebraMap A A') x hu)
  have : IsHausdorff (maximalIdeal A) A' := IsHausdorff.of_map hmap
  let φ := ResidueField.map (algebraMap A A')
  obtain ⟨J, s, hs⟩ := @Module.Finite.exists_fin _ _ _ _ φ.toAlgebra.toModule hfin
  choose a' ha' using fun j => residue_surjective (R := A') (s j)
  have lift : ∀ e : A', ∃ c : Fin J → A,
      e - ∑ j, algebraMap A A' (c j) * a' j ∈ maximalIdeal A' := by
    intro e
    letI : Module (ResidueField A) (ResidueField A') := φ.toAlgebra.toModule
    have he : residue A' e ∈ Submodule.span (ResidueField A) (Set.range s) := by rw [hs]; exact Submodule.mem_top
    obtain ⟨d, hd⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp he
    have hd' : ∑ j, φ (d j) * s j = residue A' e := hd
    choose c hc using fun j => residue_surjective (R := A) (d j)
    refine ⟨c, ?_⟩
    rw [← residue_eq_zero_iff, map_sub, map_sum, ← hd', sub_eq_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, ha', ← hc, ResidueField.map_residue]
  have stepQ : ∀ n : ℕ, ∃ H : Set A', H.Finite ∧ ∀ u ∈ maximalIdeal A' ^ n,
      u ∈ Submodule.span A H ⊔ ((maximalIdeal A') ^ (n + 1)).restrictScalars A := by
    intro n
    obtain ⟨t, ht⟩ := (IsNoetherian.noetherian ((maximalIdeal A') ^ n) : ((maximalIdeal A') ^ n).FG)
    refine ⟨Set.image2 (fun j h => a' j * h) Set.univ (t : Set A'),
      Set.Finite.image2 _ Set.finite_univ t.finite_toSet, ?_⟩
    intro u hu
    rw [← ht] at hu
    obtain ⟨N, f, g, rfl⟩ := Submodule.mem_span_set'.mp hu
    refine Submodule.sum_mem _ fun i _ => ?_
    obtain ⟨c, hc⟩ := lift (f i)
    have e1 : f i • (g i : A') = ∑ j, c j • (a' j * g i) +
        (f i - ∑ j, algebraMap A A' (c j) * a' j) * g i := by
      simp only [smul_eq_mul, Algebra.smul_def, sub_mul, Finset.sum_mul, mul_assoc]
      ring
    rw [e1]
    refine Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_image2_of_mem (Set.mem_univ j) (g i).2))))
      (Submodule.mem_sup_right ?_)
    show _ ∈ (maximalIdeal A') ^ (n + 1)
    rw [pow_succ']
    exact Ideal.mul_mem_mul hc (by rw [← ht]; exact Submodule.subset_span (g i).2)
  have cover : ∀ n : ℕ, ∃ H : Set A', H.Finite ∧ ∀ u : A',
      u ∈ Submodule.span A H ⊔ ((maximalIdeal A') ^ n).restrictScalars A := by
    intro n
    induction n with
    | zero =>
      refine ⟨∅, Set.finite_empty, fun u => Submodule.mem_sup_right ?_⟩
      rw [Submodule.restrictScalars_mem, pow_zero, Ideal.one_eq_top]
      exact Submodule.mem_top
    | succ n ih =>
      obtain ⟨H, hH, hu⟩ := ih
      obtain ⟨H', hH', hu'⟩ := stepQ n
      refine ⟨H ∪ H', hH.union hH', fun u => ?_⟩
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp (hu u)
      obtain ⟨b1, hb1, b2, hb2, rfl⟩ := Submodule.mem_sup.mp (hu' b hb)
      rw [Submodule.span_union, ← add_assoc]
      exact Submodule.add_mem_sup (Submodule.add_mem_sup ha hb1) hb2
  obtain ⟨H, hH, hu⟩ := cover k
  obtain ⟨r, f, hf⟩ := hH.fin_embedding
  have hQ : ((maximalIdeal A') ^ k).restrictScalars A ≤ (maximalIdeal A) • (⊤ : Submodule A A') := by
    rw [Ideal.smul_top_eq_map]
    exact fun y hy => hk hy
  have hR : Set.range (fun i => f i) = H := hf
  have hall := mem_span_of_forall_mem_span_sup_smul_top (maximalIdeal A) (M := A') (fun i => f i) (fun x => by
    rw [hR]; exact sup_le_sup_left hQ _ (hu x))
  rw [Module.finite_def]
  have htop : (⊤ : Submodule A A') = Submodule.span A (Set.range fun i => f i) :=
    (eq_top_iff.mpr fun x _ => hall x).symm
  rw [htop]
  exact Submodule.fg_span (Set.finite_range _)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison
