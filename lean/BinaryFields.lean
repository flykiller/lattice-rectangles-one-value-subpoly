import BinaryUnary

/- Layout of finite integer arrays. A code is admitted only after it
   re-encodes to its original integer, with no trailing fields. -/
namespace Rectangles.Grid.Binary
noncomputable section

structure Codec (α : Type) where
  write : α → List ℕ
  read : List ℕ → α × List ℕ
  valid : ∀ a rest, read (write a ++ rest) = (a,rest)

namespace Codec
variable {α β : Type}

def nat : Codec ℕ where
  write k := [k]
  read l := (l.headD 0,l.tail)
  valid _ _ := rfl

def sign : ℤ → ℕ
  | .ofNat a => 2*a
  | .negSucc a => 2*a+1

def signed (k : ℕ) : ℤ :=
  if k % 2 = 0 then Int.ofNat (k/2) else Int.negSucc (k/2)

def integer : Codec ℤ where
  write k := [sign k]
  read l := (signed (l.headD 0),l.tail)
  valid k rest := by
    change (signed (sign k),rest) = (k,rest)
    cases k <;> simp [sign,signed]
    omega

def pair (a : Codec α) (b : Codec β) : Codec (α × β) where
  write x := a.write x.1 ++ b.write x.2
  read l :=
    let x := a.read l
    let y := b.read x.2
    ((x.1,y.1),y.2)
  valid x rest := by simp only [List.append_assoc,a.valid,b.valid]

def readDep {Y : α → Type} (b : ∀ i, Codec (Y i)) (x : α × List ℕ) :
    (Σ i, Y i) × List ℕ :=
  let y := (b x.1).read x.2
  (⟨x.1,y.1⟩,y.2)

def dep {Y : α → Type} (a : Codec α) (b : ∀ i, Codec (Y i)) :
    Codec (Σ i, Y i) where
  write x := a.write x.1 ++ (b x.1).write x.2
  read l := readDep b (a.read l)
  valid x rest := by
    rw [List.append_assoc,a.valid]
    simp [readDep,Codec.valid]

def pull (f : Codec β) (forth : α → β) (back : β → α)
    (inv : Function.LeftInverse back forth) : Codec α where
  write x := f.write (forth x)
  read l := (back (f.read l).1,(f.read l).2)
  valid x rest := by simp [f.valid,inv x]

def vector (a : Codec α) : ∀ r : ℕ, Codec (Fin r → α)
  | 0 => {
      write := fun _ => []
      read := fun l => (Fin.elim0,l)
      valid := fun _ _ => Prod.ext (funext fun i => Fin.elim0 i) rfl }
  | r+1 => (pair a (vector a r)).pull
      (fun x => (x 0, Fin.tail x))
      (fun p => Fin.cons (α:=fun _ => α) p.1 p.2)
      (fun x => Fin.cons_self_tail x)

def table (ι : Type) [Fintype ι] (a : Codec α) : Codec (ι → α) :=
  let e := Fintype.equivFin ι
  (a.vector _).pull (fun x i => x (e.symm i)) (fun v i => v (e i))
    (fun x => funext fun _ => by simp)

def pack (f : Codec α) (x : α) := Unary.encode (f.write x)
def unpack (f : Codec α) (k : ℕ) := (f.read (Unary.decode k)).1

theorem roundtrip (f : Codec α) (x : α) : f.unpack (f.pack x) = x := by
  have he := f.valid x []
  rw [List.append_nil] at he
  rw [unpack,pack,Unary.decoded,he]

end Codec

structure File (D : ℕ → ℕ → Type) where
  step : ℕ
  scale : ℕ
  terms : ℕ
  data : D step terms

namespace File
variable {D : ℕ → ℕ → Type} (f : ∀ h r, Codec (D h r))

def layout : Codec (File D) where
  write x := x.step :: x.scale :: x.terms :: (f x.step x.terms).write x.data
  read l :=
    let a := Codec.nat.read l
    let b := Codec.nat.read a.2
    let c := Codec.nat.read b.2
    let d := (f a.1 c.1).read c.2
    (⟨a.1,b.1,c.1,d.1⟩,d.2)
  valid x rest := by
    cases x
    simp [Codec.nat,Codec.valid]

theorem header (x : File D) :
    x.step < Nat.log 2 ((layout f).pack x) ∧
    x.scale < Nat.log 2 ((layout f).pack x) ∧
    x.terms < Nat.log 2 ((layout f).pack x) :=
  ⟨Unary.field (by simp [layout]), Unary.field (by simp [layout]),
    Unary.field (by simp [layout])⟩

#print axioms Codec.roundtrip
#print axioms header
end File
end
end Rectangles.Grid.Binary
