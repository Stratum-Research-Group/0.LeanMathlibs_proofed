import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ProdNatOrthantToric
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension MvPolynomial Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.VariableSplitting

theorem chartOfProdNatOrthant : ChartOfProdNatOrthant.{u} := by
  intro Λ K _ _ _ p _ A r₁ b Q Q₁ e α₁ β₁ hQ T
  obtain ⟨htor, hαm, hβ, hnoeth, c, y, ymem, emem, S, TT, hα, O, echi, ey⟩ := T
  obtain ⟨P, ⟨a, ha⟩, g, hcc⟩ := TT
  change a = Fin.append α₁ 0 at hα
  subst hα
  have hα₁ : α₁ ∈ Q₁ := by convert ((hQ _).1 ha).1 using 1; funext i; simp
  have hβ₁ : β₁ ∈ Q₁ := by convert ((hQ _).1 hβ.1).1 using 1; funext i; simp
  have emem₁ : ∀ q ∈ Q₁, unitMonomial (fun i => e (Fin.castAdd b i)) q ∈ A := fun q hq => by
    rw [← unitMonomial_append_zero]; exact emem _ (inl hQ ⟨q, hq⟩).2
  let y₁ : Fin (c + b) → K := Fin.append y (fun j => ((e (Fin.natAdd r₁ j) : Kˣ) : K))
  have ymem₁ : ∀ i, y₁ i ∈ A := fun i => by
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · simp only [y₁, Fin.append_left]; exact ymem i
    · simp only [y₁, Fin.append_right]; rw [← unitMonomial_append_single]; exact emem _ (unitVector hQ j).2
  let TT₁ : ToricAdicChartPair p Q₁ (c + b) S :=
    { toToricFPair := pairOfProdNat hQ p P
      α := ⟨α₁, hα₁⟩
      g := g
      isAdicComplete := hcc }
  have hI : Ideal.span {(⟨unitMonomial (fun i => e (Fin.castAdd b i)) α₁, emem₁ α₁ hα₁⟩ : A)} =
      Ideal.span {(⟨unitMonomial e (Fin.append α₁ 0), emem _ ha⟩ : A)} :=
    congrArg (fun x => Ideal.span {x}) (Subtype.ext (unitMonomial_append_zero e α₁).symm)
  let O₁ : AdicCompletionChart TT₁ A (Ideal.span {(⟨unitMonomial (fun i => e (Fin.castAdd b i)) α₁, emem₁ α₁ hα₁⟩ : A)}) :=
    { ι := O.ι
      hπ := by rw [hI]; exact O.hπ
      modπ := fun m => by rw [hI]; exact O.modπ m
      ch0 := fun q => O.ch0 (inl hQ q) }
  refine ⟨
    { toric := isToric_of_isProdNatOrthant hQ htor
      αmem := hα₁
      βint := ⟨hβ₁, fun a' ha' => ?_⟩
      noeth := hnoeth
      c := c + b
      y := y₁
      ymem := ymem₁
      emem := emem₁
      S := S
      T := TT₁
      hα := rfl
      O := O₁
      echi := fun q => ?_
      ey := fun i => ?_ }⟩
  · obtain ⟨n, hn⟩ := hβ.2 _ (inl hQ ⟨a', ha'⟩).2
    refine ⟨n, ?_⟩
    convert ((hQ _).1 hn).1 using 1; funext i; simp [inl]
  · have h : (⟨unitMonomial (fun i => e (Fin.castAdd b i)) q, emem₁ q q.2⟩ : A) =
        ⟨unitMonomial e (inl hQ q).1, emem _ (inl hQ q).2⟩ := Subtype.ext (unitMonomial_append_zero e q.1).symm
    rw [h]; exact echi (inl hQ q)
  · refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · have h : (⟨y₁ (Fin.castAdd b i), ymem₁ _⟩ : A) = ⟨y i, ymem i⟩ :=
        Subtype.ext (by simp only [y₁, Fin.append_left])
      have h2 : TT₁.y (Fin.castAdd b i) = P.y i :=
        Fin.append_left P.y (fun j => P.χ (Multiplicative.ofAdd (unitVector hQ j))) i
      show O.ι _ = _
      rw [h, h2]; exact ey i
    · have h : (⟨y₁ (Fin.natAdd c j), ymem₁ _⟩ : A) = ⟨unitMonomial e (unitVector hQ j).1, emem _ (unitVector hQ j).2⟩ :=
        Subtype.ext (by simp only [y₁, Fin.append_right]; exact (unitMonomial_append_single e j).symm)
      have h2 : TT₁.y (Fin.natAdd c j) = P.χ (Multiplicative.ofAdd (unitVector hQ j)) :=
        Fin.append_right P.y (fun j => P.χ (Multiplicative.ofAdd (unitVector hQ j))) j
      show O.ι _ = _
      rw [h, h2]; exact echi (unitVector hQ j)

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.VariableSplitting
