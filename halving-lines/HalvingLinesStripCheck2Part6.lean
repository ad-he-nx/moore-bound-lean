module

public import HalvingLinesStripData2

@[expose] public section


namespace HalvingLines
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0

theorem stripCertificate2_chunk48 : stripCertificateChunkCheck30 2 stripCertificate2 12288 = true := by
  decide +kernel

theorem stripCertificate2_chunk49 : stripCertificateChunkCheck30 2 stripCertificate2 12544 = true := by
  decide +kernel

theorem stripCertificate2_chunk50 : stripCertificateChunkCheck30 2 stripCertificate2 12800 = true := by
  decide +kernel

theorem stripCertificate2_chunk51 : stripCertificateChunkCheck30 2 stripCertificate2 13056 = true := by
  decide +kernel

theorem stripCertificate2_chunk52 : stripCertificateChunkCheck30 2 stripCertificate2 13312 = true := by
  decide +kernel

theorem stripCertificate2_chunk53 : stripCertificateChunkCheck30 2 stripCertificate2 13568 = true := by
  decide +kernel

theorem stripCertificate2_chunk54 : stripCertificateChunkCheck30 2 stripCertificate2 13824 = true := by
  decide +kernel

theorem stripCertificate2_chunk55 : stripCertificateChunkCheck30 2 stripCertificate2 14080 = true := by
  decide +kernel

end HalvingLines
