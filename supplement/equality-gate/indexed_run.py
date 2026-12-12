"""Reproduce the pre-simplification reader suite using the same test harness."""
import test_run as tests
from indexed import Read

# The indexed reader emits a triple, the later reader a slot number.
# Match the replay function to the former interface.
class Adapter(Read):
    def run(self,t,emit=None):
        def send(event):
            if isinstance(event,tuple):
                # Replay uses only the three fields. Remaining pointer is irrelevant.
                event=tests.SLOTS.index(event+('E',))
            if emit:emit(event)
        return super().run(t,send)

if __name__=='__main__':
    tests.Read=Adapter
    tests.test(tests.switch,8192)
    tests.test(tests.drift,8192)
    tests.test(tests.increment,262144)
