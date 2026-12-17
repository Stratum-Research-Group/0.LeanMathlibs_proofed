import Foliation.AllRanks.Global.Assembly.StronglyGoodAlongLocalMap

universe u

namespace Foliation.AllRanks.Global.Assembly

open IsLocalRing Statement.RationalCharts

variable {k : Type*} [Field k] {O O' : Type*} [CommRing O] [CommRing O'] [Algebra k O] [Algebra k O']
  [IsLocalRing O] [IsLocalRing O'] [Algebra O O'] [IsScalarTower k O O'] [IsLocalHom (algebraMap O O')]

theorem isStronglyGood_of_local_map
    (hres : ∀ y : O', ∃ x : O, y - algebraMap O O' x ∈ maximalIdeal O')
    (hm : ∀ y ∈ maximalIdeal O', y ∈ (maximalIdeal O).map (algebraMap O O'))
    (hm2 : ∀ x : O, algebraMap O O' x ∈ maximalIdeal O' ^ 2 → x ∈ maximalIdeal O ^ 2)
    (TT : Submodule O (Derivation k O O)) (TT' : Submodule O' (Derivation k O' O'))
    {ι : Type*} [Fintype ι] (e : ι → Derivation k O O) (he : ∀ l, e l ∈ TT)
    (hsp : ∀ X ∈ TT, ∃ c : ι → O, X = ∑ l, c l • e l)
    (hun : ∀ c : ι → O, ∑ l, c l • e l = 0 → ∀ l, c l = 0)
    (e' : ι → Derivation k O' O') (he' : ∀ l, e' l ∈ TT')
    (hext : ∀ l a, e' l (algebraMap O O' a) = algebraMap O O' (e l a))
    (hsp' : ∀ X ∈ TT', ∃ c : ι → O', X = ∑ l, c l • e' l)
    (hun' : ∀ c : ι → O', ∑ l, c l • e' l = 0 → ∀ l, c l = 0)
    (h : IsStronglyGood TT) : IsStronglyGood TT' := by
  classical
  obtain ⟨s, c, X, f, a, hX, hf, ha, hnil⟩ := h
  choose α hα using fun j => hsp (X j) (hX.1 j).1
  let X' : Fin s → Derivation k O' O' := fun j => ∑ l, algebraMap O O' (α j l) • e' l
  have hAval : ∀ (γ : ι → O) (x : O),
      (∑ l, algebraMap O O' (γ l) • e' l) (algebraMap O O' x) = algebraMap O O' ((∑ l, γ l • e l) x) := by
    intro γ x
    rw [derivation_finsetSum_smul_apply, derivation_finsetSum_smul_apply, map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hext, map_mul]
  have hX'val : ∀ j x, X' j (algebraMap O O' x) = algebraMap O O' (X j x) := fun j x => by
    rw [hα j]; exact hAval (α j) x
  have hX'T : ∀ j, X' j ∈ TT' := fun j => Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (he' l)
  have hresum : ∀ (b : Fin s → O'), ∑ j, b j • X' j = ∑ l, (∑ j, b j * algebraMap O O' (α j l)) • e' l := by
    intro b
    simp only [X', Finset.smul_sum, smul_smul, Finset.sum_smul]
    exact Finset.sum_comm
  have hresumO : ∀ (b : Fin s → O), ∑ j, b j • X j = ∑ l, (∑ j, b j * α j l) • e l := by
    intro b
    simp only [hα, Finset.smul_sum, smul_smul, Finset.sum_smul]
    exact Finset.sum_comm

  let ψ0 : ResidueField O →+* ResidueField O' := ResidueField.map (algebraMap O O')
  have hψ0 : ∀ x : O, ψ0 (residue O x) = residue O' (algebraMap O O' x) := fun x => ResidueField.map_residue _ x
  have hψbij : Function.Bijective ψ0 := by
    refine ⟨ψ0.injective, fun y => ?_⟩
    obtain ⟨y, rfl⟩ := residue_surjective (R := O') y
    obtain ⟨x, hx⟩ := hres y
    refine ⟨residue O x, ?_⟩
    rw [hψ0, eq_comm, ← sub_eq_zero, ← map_sub, residue_eq_zero_iff]
    exact hx
  let ψ : ResidueField O ≃+* ResidueField O' := RingEquiv.ofBijective ψ0 hψbij
  let Ψ : AlgebraicClosure (ResidueField O') ≃+* AlgebraicClosure (ResidueField O) :=
    IsAlgClosure.equivOfEquiv (AlgebraicClosure (ResidueField O')) (AlgebraicClosure (ResidueField O)) ψ.symm
  have hΨ : ∀ x : O, Ψ (algebraMap (ResidueField O') (AlgebraicClosure (ResidueField O'))
      (residue O' (algebraMap O O' x))) =
      algebraMap (ResidueField O) (AlgebraicClosure (ResidueField O)) (residue O x) := by
    intro x
    rw [IsAlgClosure.equivOfEquiv_algebraMap]
    congr 1
    rw [RingEquiv.symm_apply_eq]
    exact (hψ0 x).symm
  refine ⟨s, c, X', fun i => algebraMap O O' (f i), fun j i l => algebraMap O O' (a j i l),
    ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  ·
    intro j
    refine ⟨hX'T j, derivation_maps_maximalIdeal_of_base hres hm (X' j) fun x => ?_⟩
    rw [hX'val]
    exact (algebraMap_mem_maximalIdeal_iff _).2 ((hX.1 j).2 x)
  ·
    intro Y hY
    obtain ⟨cY, hcY⟩ := hsp' Y hY.1
    choose γ hγ using fun l => hres (cY l)
    let Y0 : Derivation k O O := ∑ l, γ l • e l
    have hY0T : Y0 ∈ TT := Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (he l)
    have hdec : (∑ l, algebraMap O O' (γ l) • e' l) = Y - ∑ l, (cY l - algebraMap O O' (γ l)) • e' l := by
      rw [hcY]; simp [sub_smul, Finset.sum_sub_distrib]
    have hY0ii : IsSingularDerivationIn TT Y0 := by
      refine ⟨hY0T, fun x => (algebraMap_mem_maximalIdeal_iff (O' := O') _).1 ?_⟩
      rw [← hAval, hdec, Derivation.sub_apply, derivation_finsetSum_smul_apply]
      exact sub_mem (hY.2 _) (Submodule.sum_mem _ fun l _ => Ideal.mul_mem_right _ _ (hγ l))
    obtain ⟨b, hb⟩ := hX.2.1 Y0 hY0ii
    obtain ⟨μ, hμ, hμeq⟩ := (mem_smul_iff_coord TT (maximalIdeal O) e he hsp _).1 hb
    have hY0b : Y0 - ∑ j, b j • X j = ∑ l, (γ l - ∑ j, b j * α j l) • e l := by
      rw [hresumO]; simp [Y0, sub_smul, Finset.sum_sub_distrib]
    have hco := coord_eq_of_linearIndependent e hun _ _ (hY0b.symm.trans hμeq)
    refine ⟨fun j => algebraMap O O' (b j), ?_⟩
    refine (mem_smul_iff_coord TT' (maximalIdeal O') e' he' hsp' _).2
      ⟨fun l => (cY l - algebraMap O O' (γ l)) + algebraMap O O' (γ l - ∑ j, b j * α j l), fun l => ?_, ?_⟩
    · refine add_mem (hγ l) ((algebraMap_mem_maximalIdeal_iff _).2 ?_)
      rw [congrFun hco l]; exact hμ l
    · rw [hresum, hcY, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← sub_smul]
      congr 1
      simp only [map_sub, map_sum, map_mul]
      ring
  ·
    intro b' hb'
    choose β hβ using fun j => hres (b' j)
    rw [hresum] at hb'
    obtain ⟨μ, hμ, hμeq⟩ := (mem_smul_iff_coord TT' (maximalIdeal O') e' he' hsp' _).1 hb'
    have hc := coord_eq_of_linearIndependent e' hun' _ _ hμeq
    have hco : ∀ l, ∑ j, β j * α j l ∈ maximalIdeal O := fun l => (algebraMap_mem_maximalIdeal_iff (O' := O') _).1 (by
      have e1 : algebraMap O O' (∑ j, β j * α j l) = ∑ j, b' j * algebraMap O O' (α j l) -
          ∑ j, (b' j - algebraMap O O' (β j)) * algebraMap O O' (α j l) := by
        simp only [map_sum, map_mul, sub_mul, Finset.sum_sub_distrib]; ring
      rw [e1]
      refine sub_mem ?_ (Submodule.sum_mem _ fun j _ => Ideal.mul_mem_right _ _ (hβ j))
      rw [congrFun hc l]; exact hμ l)
    have hmem : ∑ j, β j • X j ∈ maximalIdeal O • TT := by
      rw [hresumO]; exact (mem_smul_iff_coord TT (maximalIdeal O) e he hsp _).2 ⟨_, hco, rfl⟩
    intro j
    have hj := hX.2.2 β hmem j
    have e1 : b' j = (b' j - algebraMap O O' (β j)) + algebraMap O O' (β j) := by ring
    rw [e1]; exact add_mem (hβ j) ((algebraMap_mem_maximalIdeal_iff _).2 hj)
  ·
    intro i
    refine ⟨(algebraMap_mem_maximalIdeal_iff _).2 (hf.1 i).1, fun Y hY => ?_⟩
    obtain ⟨cY, rfl⟩ := hsp' Y hY
    rw [derivation_finsetSum_smul_apply]
    refine Submodule.sum_mem _ fun l _ => Ideal.mul_mem_left _ _ ?_
    rw [hext]; exact (algebraMap_mem_maximalIdeal_iff _).2 ((hf.1 i).2 _ (he l))
  ·
    intro g hg
    obtain ⟨x, hxm, hx⟩ := exists_approx_mod_maximalIdeal_sq hres hm g hg.1
    have hxCC : IsInvariantCotangentElt TT x := by
      refine ⟨hxm, fun Y hY => ?_⟩
      obtain ⟨cY, rfl⟩ := hsp Y hY
      rw [derivation_finsetSum_smul_apply]
      refine Submodule.sum_mem _ fun l _ => Ideal.mul_mem_left _ _ ?_
      rw [← algebraMap_mem_maximalIdeal_iff (O' := O'), ← hext]
      have e1 : e' l (algebraMap O O' x) = e' l g - e' l (g - algebraMap O O' x) := by rw [map_sub]; ring
      rw [e1]
      exact sub_mem (hg.2 _ (he' l)) (derivation_mem_maximalIdeal_of_mem_sq _ _ hx)
    obtain ⟨b, hb⟩ := hf.2.1 x hxCC
    refine ⟨fun i => algebraMap O O' (b i), ?_⟩
    have e1 : g - ∑ i, algebraMap O O' (b i) * algebraMap O O' (f i) =
        (g - algebraMap O O' x) + algebraMap O O' (x - ∑ i, b i * f i) := by
      simp only [map_sub, map_sum, map_mul]; ring
    rw [e1]; exact add_mem hx (algebraMap_mem_maximalIdeal_sq hb)
  ·
    intro b' hb'
    choose β hβ using fun i => hres (b' i)
    have h2 : ∑ i, β i * f i ∈ maximalIdeal O ^ 2 := hm2 _ (by
      have e1 : algebraMap O O' (∑ i, β i * f i) = ∑ i, b' i * algebraMap O O' (f i) -
          ∑ i, (b' i - algebraMap O O' (β i)) * algebraMap O O' (f i) := by
        simp only [map_sum, map_mul, sub_mul, Finset.sum_sub_distrib]; ring
      rw [e1]
      refine sub_mem hb' (Submodule.sum_mem _ fun i _ => ?_)
      rw [pow_two]; exact Ideal.mul_mem_mul (hβ i) ((algebraMap_mem_maximalIdeal_iff _).2 (hf.1 i).1))
    intro i
    have hi := hf.2.2 β h2 i
    have e1 : b' i = (b' i - algebraMap O O' (β i)) + algebraMap O O' (β i) := by ring
    rw [e1]; exact add_mem (hβ i) ((algebraMap_mem_maximalIdeal_iff _).2 hi)
  ·
    intro j i
    have e1 : X' j (algebraMap O O' (f i)) - ∑ l, algebraMap O O' (a j i l) * algebraMap O O' (f l) =
        algebraMap O O' (X j (f i) - ∑ l, a j i l * f l) := by
      rw [hX'val]; simp only [map_sub, map_sum, map_mul]
    rw [e1]; exact algebraMap_mem_maximalIdeal_sq (ha j i)
  ·
    intro cv' hcv' hn'
    refine hnil (fun j => Ψ (cv' j)) (fun h0 => hcv' (funext fun j => ?_)) ?_
    · have := congrFun h0 j
      simpa using this
    · have key : (Ψ.toRingHom.mapMatrix (m := Fin c)) (∑ j, cv' j • Matrix.of (fun i l : Fin c =>
          algebraMap (ResidueField O') (AlgebraicClosure (ResidueField O')) (residue O' (algebraMap O O' (a j i l))))) =
          ∑ j, Ψ (cv' j) • Matrix.of (fun i l : Fin c =>
            algebraMap (ResidueField O) (AlgebraicClosure (ResidueField O)) (residue O (a j i l))) := by
        ext i l
        simp [Matrix.sum_apply, hΨ]
      rw [← key]
      exact hn'.map _
